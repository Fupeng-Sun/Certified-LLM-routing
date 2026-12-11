"""Step A: exhaustively compare recorded-label and per-ensemble NQ votes, offline.

Run from the repository root: .venv/bin/python -m freetext.compare_grouping --out DIR --legacy-csv FILE
The input must be the pre-migration long CSV (or pass --legacy-csv its saved copy).
"""
import argparse
import itertools
import json
from pathlib import Path
import numpy as np
import pandas as pd
from numba import njit, prange
from freetext.judging import load_real, vote, letter_data, query_order, full_observation_extra, SMALL_JUDGE_COST


@njit(parallel=True)
def compare(codes, same, agree, corr, cost, bench, oldcodes, oldsame, oldagree, oldcorr, oldcost, combos, n0, n1):
    # sums for old/new agreement and cost, outcome differences, calls, used, full-call costs
    out = np.zeros((n1-n0+1, len(combos), 16))
    for c in prange(len(combos)):
        for k in range(n1-n0+1):
            n = n0+k
            w, f, p, j, u = vote(codes, same, cost, bench, combos[c], n, True)
            wo, fo, po, jo, uo = vote(oldcodes, oldsame, oldcost, bench, combos[c], n, True, 0.)
            wf, ff, pf, jf, uf = vote(codes, same, cost, bench, combos[c], n, False)
            wof, fof, pof, _, _ = vote(oldcodes, oldsame, oldcost, bench, combos[c], n, False, 0.)
            for t in range(len(w)):
                a = f[t] or agree[t,w[t]]; ao = fo[t] or oldagree[t,wo[t]]
                x = corr[t,w[t]]; xo = oldcorr[t,wo[t]]
                out[k,c,0] += a; out[k,c,1] += ao
                out[k,c,2] += p[t]; out[k,c,3] += po[t]
                out[k,c,4] += codes[t,w[t]] != codes[t,wo[t]]
                out[k,c,5] += a != ao; out[k,c,6] += f[t] != fo[t]
                out[k,c,7] += j[t]; out[k,c,8] += uo[t]
                out[k,c,9] += f[t]; out[k,c,10] += fo[t]
                out[k,c,11] += pf[t]; out[k,c,12] += pof[t]
                out[k,c,13] += jf[t]
                out[k,c,14] += codes[t,w[t]] != codes[t,wf[t]] or f[t] != ff[t]
                out[k,c,15] += x != xo
    return out


def run(out, legacy_csv):
    ns = {}; exec(compile(Path('build/stages/00_setup.py').read_text(), '00_setup.py', 'exec'), ns)
    cfg = ns['DATASETS']['nqopen']; d = load_real(); names=d['models']; b=d['bench']; T=len(d['codes'])
    order = [j for j in query_order(names,cfg['prices'],cfg['price_blend']) if j != b]
    raw = pd.read_csv(legacy_csv)
    piv=lambda col: raw.pivot(index='query_number',columns='model_name',values=col).loc[d['queries'],names]
    enc={v:i for i,v in enumerate(cfg['options'])}; enc['INVALID']=26
    oldpred=piv('predicted_option').fillna('INVALID').apply(lambda s:s.map(enc)).to_numpy(np.int32)
    gt=raw.drop_duplicates('query_number').set_index('query_number').loc[d['queries'],'ground_truth_option'].map(enc).to_numpy(np.int32)
    old=letter_data(oldpred,gt,piv('total_cost_usd').to_numpy(float),b,26)
    rows=[]
    for size in range(1,len(order)+1):
        combos=np.array(list(itertools.combinations(order,size)),np.int32)
        z=compare(d['codes'],d['same'],d['agreement'],d['correct'],d['cost'],b,
                  old['codes'],old['same'],old['agreement'],old['correct'],old['cost'],combos,size//2+1,size)
        for k,n in enumerate(range(size//2+1,size+1)):
            block=pd.DataFrame(z[k],columns=['new_a','old_a','new_cost','old_cost','answer_diff','agreement_diff',
                'fallback_diff','new_calls','old_calls','new_fallback','old_fallback','new_full_cost','old_full_cost',
                'new_full_calls','sequential_mismatch','accuracy_diff'])
            block['size']=size; block['n']=n
            block['mask']=[sum(1<<j for j in sub) for sub in combos]
            rows.append(block)
        print(f'size {size}: {len(combos)} teams',flush=True)
    R=pd.concat(rows,ignore_index=True); P=len(R)
    R.to_csv(out/'stepA_ensembles.csv.gz',index=False,compression='gzip')
    extra=full_observation_extra(d['codes'],b,-1)
    qtile=lambda v: {str(q):float(np.quantile(v,q)) for q in [0,.01,.05,.25,.5,.75,.95,.99,1]}
    result=dict(questions=T,ensembles=P,query_order=[names[j] for j in order],
        shares={key:float(R[key].sum()/(P*T)) for key in ['answer_diff','agreement_diff','fallback_diff','accuracy_diff']},
        sequential_mismatches=int(R.sequential_mismatch.sum()),
        changes={key:dict(count=int((np.abs(v)>1e-12).sum()),signed_quantiles=qtile(v),absolute_quantiles=qtile(np.abs(v)))
                 for key,v in [('agreement_pp',(R.new_a-R.old_a)/T*100),('cost_usd_per_query',(R.new_cost-R.old_cost)/T),
                               ('all_members_cost_usd_per_query',(R.new_full_cost-R.old_full_cost)/T)]},
        calls_per_vote=dict(new_mean=float(R.new_calls.sum()/(P*T)),old_mean=float(R.old_calls.sum()/(P*T)),
                            new_all_members_mean=float(R.new_full_calls.sum()/(P*T)),
                            ensemble_mean_quantiles=qtile(R.new_calls/T)),
        exploration=dict(new_small_calls_mean=float(((extra-.00039)/SMALL_JUDGE_COST).mean()),
                         new_small_calls_quantiles=qtile((extra-.00039)/SMALL_JUDGE_COST),old_small_calls=15,
                         new_mean_usd=float((d['cost'].sum(1)+extra).mean()),
                         old_mean_usd=float((old['cost'].sum(1)+.00039).mean()),haiku_usd=.00039))
    choices=[]
    for a in np.round(np.arange(.70,.995,.01),2):
        ch={}
        for prefix in ['old','new']:
            eligible=R[R[prefix+'_a']/T>=a-1e-12]
            idx=eligible[prefix+'_cost'].idxmin() if len(eligible) else None
            cost0=d['cost'][:,b].sum()
            if idx is None or R.loc[idx,prefix+'_cost']>cost0:
                ch[prefix]=dict(mask=0,n=0,agreement=1.,mean_usd=cost0/T,models=['benchmark alone'])
            else:
                r=R.loc[idx]; mask=int(r['mask'])
                ch[prefix]=dict(mask=mask,n=int(r.n),agreement=float(r[prefix+'_a']/T),mean_usd=float(r[prefix+'_cost']/T),
                    models=[names[j] for j in order if mask>>j&1])
        choices.append(dict(target=float(a),changed=(ch['old']['mask'],ch['old']['n'])!=(ch['new']['mask'],ch['new']['n']),**ch))
    result['choices']=choices
    (out/'stepA.json').write_text(json.dumps(result,indent=2))
    lines=['# Step A — exhaustive NQ comparison (Codex · GPT-6)', '',
        f'{P:,} nontrivial ensembles × {T:,} real questions; trivial ensemble also included in the target search.',
        'Both rules use the fixed list-price order of sequential execution. Costs below are sequential unless stated.',
        'The legacy code returns letters, not a unique text. For the returned-answer comparison, its text is the first member of the winning legacy-label group in this same order; fallback returns GPT-4o. Equality of returned answers means equality after normalize. Agreement and fallback comparisons do not need this convention.', '',
        '| Difference | Share of (ensemble, question) pairs |','|---|---:|']
    for key,v in result['shares'].items(): lines.append(f'| {key} | {100*v:.6f}% |')
    lines+=['','| Quantity (new − old) | Ensembles changed | min | 5% | 25% | median | 75% | 95% | max |','|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for key,v in result['changes'].items():
        qs=v['signed_quantiles'];lines.append('| '+key+' | '+str(v['count'])+' | '+' | '.join(f'{qs[str(q)]:.8g}' for q in [0,.05,.25,.5,.75,.95,1])+' |')
    lines+=['',f"Sequential vs all-members returned-answer/fallback mismatches: {result['sequential_mismatches']}.",
        f"Paid small-judge calls per vote, pooled over ensembles and questions: new {result['calls_per_vote']['new_mean']:.6f}, old charge {result['calls_per_vote']['old_mean']:.6f}; all-members new {result['calls_per_vote']['new_all_members_mean']:.6f}.",
        f"Full observation: new {result['exploration']['new_small_calls_mean']:.6f} small-judge calls per question vs 15 before; mean cost ${result['exploration']['new_mean_usd']:.8f} vs ${result['exploration']['old_mean_usd']:.8f}. Both include the recorded batched Haiku cost $0.00039 per explored question.",
        'Every unequal, nonempty candidate-model pair is charged separately in exploration; normalized-identical pairs are free. Empty answers abstain without comparisons.',
        '',f"Cheapest feasible ensemble changes at {sum(c['changed'] for c in choices)} of the 30 agreement targets.",
        '| Target | Changed | Old members; n; agreement; mean USD | New members; n; agreement; mean USD |','|---|---|---|---|']
    for c in choices:
        fmt=lambda d: f"{', '.join(d['models'])}; {d['n']}; {d['agreement']:.3f}; {d['mean_usd']:.8f}"
        lines.append(f"| {c['target']:.2f} | {c['changed']} | {fmt(c['old'])} | {fmt(c['new'])} |")
    lines+=['','All signed and absolute quantiles (0, 1, 5, 25, 50, 75, 95, 99, 100%) and per-ensemble comparison-call quantiles are in `stepA.json`; per-ensemble sums are in `stepA_ensembles.csv.gz`. Costs of all-members execution are reported separately there. Opus correctness here is compared with the old single-correct-letter convention. No model or API was called.']
    (out/'stepA.md').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--legacy-csv',type=Path,required=True)
    args=ap.parse_args();args.out.mkdir(parents=True,exist_ok=True);run(args.out,args.legacy_csv)
