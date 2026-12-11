"""Recorded NQ judgments and Wolfram's ordered, per-ensemble vote. No model calls.

Real answers retain their normalized identity, pairwise small-judge decisions, Haiku
agreement and Opus correctness separately. Synthetic letters use equality as a
transitive judge; unequal comparisons still incur the small judge's price.
All prices are USD. Empty normalized answers abstain and require no comparisons.
"""
import itertools
import json
from functools import lru_cache

import numpy as np
import pandas as pd
from numba import njit, prange

from freetext.common import RAW, normalize

SMALL_JUDGE_COST = 2.81e-5
HAIKU_QUERY_COST = 0.00031  # judge of the agreement (agreement_judge.py): about 780 input and 470 output tokens of Claude Haiku 5.5 per query


@lru_cache(maxsize=8)
def _records(path):
    return {r['id']: r for r in (json.loads(s) for s in open(path))}


def load_real(models=None, queries=None):
    """Align recorded judgments to the CSV's model names and query_number order."""
    df = pd.read_csv(RAW.parent / 'nqopen_16models_long.csv.gz', keep_default_na=False)
    models = sorted(df.model_name.unique()) if models is None else list(models)
    meta = df.drop_duplicates('query_number').set_index('query_number').sort_index()
    if queries is not None:
        meta = meta.loc[list(queries)]
    piv = lambda col: df.pivot(index='query_number', columns='model_name', values=col).loc[meta.index, models]
    texts = piv('raw_answer').map(normalize).to_numpy()
    codes = np.full(texts.shape, -1, np.int32)
    for t, row in enumerate(texts):
        ids = {v: j for j, v in enumerate(dict.fromkeys(v for v in row if v))}
        codes[t] = [ids.get(v, -1) for v in row]
    H = _records(str(RAW.parent / 'agreement_judge_claude-haiku-5-5_cli.jsonl'))
    O = _records(str(RAW.parent / 'frontier_judge_claude-opus-5-5_cli.jsonl'))
    small = {(r['id'], r['a'], r['b']): bool(r['same']) for r in
             (json.loads(s) for s in open(RAW.parent / 'small_judge_qwen3.5_9b.jsonl'))}
    bench = models.index('gpt-4o-2024-08-06')
    T, M = codes.shape
    same = np.zeros((T, M, M), np.bool_)
    agreement = np.zeros((T, M), np.bool_)
    correct = np.zeros((T, M), np.bool_)
    for t, hid in enumerate(meta.helm_instance_id):
        nb = texts[t, bench]
        for j, a in enumerate(texts[t]):
            if not a:
                continue
            agreement[t, j] = a == nb or H[hid]['answers'][a]['same']
            correct[t, j] = O[hid]['benchmark_correct'] if a == nb else O[hid]['answers'][a]['correct']
            for k, b in enumerate(texts[t]):
                if b:
                    same[t, j, k] = a == b or small[(hid, min(a, b), max(a, b))]
    # Referring a query to the benchmark agrees by definition, even if it abstains.
    agreement[:, bench] = True
    # Compute bare model costs from the original token counts, independently of legacy CSV charges.
    from freetext.build_labels import NAME
    from freetext.evaluate import PRICE
    price = {v[0]: PRICE[k] for k, v in NAME.items()}
    ins = piv('prompt_tokens').to_numpy(float)
    outs = piv('completion_tokens').apply(pd.to_numeric, errors='coerce').to_numpy(float)
    raw = piv('raw_answer').to_numpy()
    outs = np.where(np.isfinite(outs) & (outs > 0), outs,
                    np.array([[max(1, len(a) / 4) for a in row] for row in raw]))
    cost = (ins * np.array([price[m][0] for m in models]) +
            outs * np.array([price[m][1] for m in models])) / 1e6
    return dict(models=models, queries=meta.index.to_numpy(), codes=codes, same=same,
                agreement=agreement, correct=correct, cost=cost, bench=bench)


def query_order(models, prices, blend):
    return sorted(range(len(models)), key=lambda j: (sum(a*b for a,b in zip(prices[models[j]], blend)), models[j]))


def full_observation_extra(pred, bench, invalid, call_cost=SMALL_JUDGE_COST):
    """All candidate MODEL pairs with unequal valid answers, plus one batched Haiku call.

    Repeated pairs of distinct texts across models are charged separately: exploration
    compares every pair of candidate models as in Section 2. Identical answers are free.
    """
    aux = [j for j in range(pred.shape[1]) if j != bench]
    counts = np.zeros(len(pred), np.int64)
    for j, k in itertools.combinations(aux, 2):
        counts += (pred[:, j] != invalid) & (pred[:, k] != invalid) & (pred[:, j] != pred[:, k])
    return counts * call_cost + HAIKU_QUERY_COST


@njit
def add_letter(reps, ng, val):
    """Visit representatives in insertion order; equality is free; return (ng, paid calls)."""
    calls = 0
    for j in range(ng):
        if reps[j] == val:
            return ng, calls
        calls += 1
    reps[ng] = val
    return ng + 1, calls


@njit
def vote(codes, same, cost, bench, sub, n, sequential=True, call_cost=SMALL_JUDGE_COST):
    """Per-query (returned model, fallback, USD cost, paid comparisons, members called)."""
    T = codes.shape[0]; size = len(sub)
    winners = np.full(T, bench, np.int32)
    fallback = np.ones(T, np.bool_)
    paid = np.zeros(T); calls = np.zeros(T, np.int64); used = np.zeros(T, np.int64)
    reps = np.empty(size, np.int32); counts = np.empty(size, np.int32)
    for t in range(T):
        ng = 0; mf = 0; lead = -1
        for pos in range(size):
            m = sub[pos]; paid[t] += cost[t, m]; used[t] += 1
            if codes[t, m] >= 0:
                group = ng
                for g in range(ng):
                    r = reps[g]
                    if codes[t, m] != codes[t, r]:
                        calls[t] += 1; paid[t] += call_cost
                    if same[t, m, r]:
                        group = g; break
                if group == ng:
                    reps[ng] = m; counts[ng] = 0; ng += 1
                counts[group] += 1
                if counts[group] > mf:
                    mf = counts[group]; lead = reps[group]
            if sequential and (mf >= n or mf + size-pos-1 < n):
                break
        if mf >= n:
            winners[t] = lead; fallback[t] = False
        else:
            paid[t] += cost[t, bench]
    return winners, fallback, paid, calls, used


@njit(parallel=True)
def team_stats(codes, same, agreement, correct, cost, bench, combos, n0, n1, sequential=False,
               call_cost=SMALL_JUDGE_COST):
    """Sums, axes (threshold, team, metric): correctness, agreement, cost, fallback,
    wrong nonfallback, paid comparisons, members called. Rates are fractions, not percent.
    """
    T = codes.shape[0]
    out = np.zeros((n1-n0+1, len(combos), 7))
    for c in prange(len(combos)):
        sub=combos[c];size=len(sub);nn=n1-n0+1
        reps=np.empty(size,np.int32);counts=np.empty(size,np.int32);stopped=np.empty(nn,np.bool_)
        for t in range(T):
            ng=0;mf=0;lead=-1;paid=0.;calls=0;remaining=nn
            stopped[:]=False
            for pos in range(size):
                m=sub[pos];paid+=cost[t,m]
                if codes[t,m]>=0:
                    group=ng
                    for g in range(ng):
                        r=reps[g]
                        if codes[t,m]!=codes[t,r]: calls+=1;paid+=call_cost
                        if same[t,m,r]: group=g;break
                    if group==ng: reps[ng]=m;counts[ng]=0;ng+=1
                    counts[group]+=1
                    if counts[group]>mf: mf=counts[group];lead=reps[group]
                for k in range(nn):
                    n=n0+k
                    if stopped[k]: continue
                    if pos!=size-1 and (not sequential or (mf<n and mf+size-pos-1>=n)): continue
                    fb=mf<n;w=bench if fb else lead;ok=correct[t,w]
                    out[k,c,0]+=ok
                    out[k,c,1]+=fb or agreement[t,w]
                    out[k,c,2]+=paid+(cost[t,bench] if fb else 0.)
                    out[k,c,3]+=fb
                    out[k,c,4]+=not fb and not ok
                    out[k,c,5]+=calls
                    out[k,c,6]+=pos+1
                    stopped[k]=True;remaining-=1
                if remaining==0: break
    return out


def stats(d, combos, n0, n1, sequential=False):
    return team_stats(d['codes'], d['same'], d['agreement'], d['correct'], d['cost'],
                      d['bench'], np.asarray(combos, np.int32), n0, n1, sequential)


def letter_data(pred, gt, cost, bench, invalid):
    """Synthetic equality judge in the same interface as the recorded real decisions."""
    codes = np.where(pred == invalid, -1, pred).astype(np.int32)
    valid = codes >= 0
    same = (codes[:,:,None] == codes[:,None,:]) & valid[:,:,None] & valid[:,None,:]
    return dict(codes=codes, same=same, cost=cost, bench=bench,
                agreement=(codes == codes[:,bench,None]) & valid,
                correct=(codes == gt[:,None]) & valid)


def independent_calls(p, invalid, nlabels):
    """Expected all-members judge calls under the Section 3 independent-label model.

    Wrong labels are uniform. State = number of distinct wrong labels already seen,
    and the position (1-based) of the correct representative, or zero if unseen.
    This prices the prediction's equality judge; it does not replace the real judge.
    Inputs are (teams, members) arrays, in the fixed query order.
    """
    B,N=p.shape;L=nlabels-1
    dp=np.zeros((B,N+1,N+2));dp[:,0,0]=1.;result=np.zeros(B)
    for j in range(N):
        nxt=np.zeros_like(dp);pc=p[:,j];pi=invalid[:,j];pw=1-pc-pi
        for w in range(j+1):
            for r in range(w+2):
                mass=dp[:,w,r]
                if not mass.any(): continue
                ng=w+int(r>0)
                # A correct answer visits the wrong groups before its representative.
                result+=mass*pc*(w if r==0 else r-1)
                # Existing wrong representatives are exchangeable; their positions sum
                # to 0+...+(ng-1), excluding the correct representative when present.
                existing_sum=ng*(ng-1)/2-(r-1 if r else 0)
                result+=mass*pw*(existing_sum/L+(L-w)/L*ng)
                nxt[:,w,r]+=mass*(pi+pw*w/L)
                nxt[:,w,r if r else w+1]+=mass*pc
                nxt[:,w+1,r]+=mass*pw*(L-w)/L
        dp=nxt
    return result
