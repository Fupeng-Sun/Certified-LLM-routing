"""Offline regression/smoke checks; writes only to a temporary directory.

Run: .venv/bin/python -m freetext.test_judging [--baseline-dir DIR/source]
The optional baseline compares the unchanged tasks' numerical outputs byte for byte
with stage sources saved before this migration, rather than comparing rounded values.
"""
import argparse
import ast
import hashlib
import itertools
import json
import tempfile
from pathlib import Path
import numpy as np
import pandas as pd
from freetext.judging import (vote, stats, letter_data, load_real, add_letter,
                             full_observation_extra, independent_calls, SMALL_JUDGE_COST, HAIKU_QUERY_COST)

ROOT = Path(__file__).resolve().parents[1]
STAGES = ['03_generator.py','04_validation.py','05_lookahead.py','06_thriftllm.py',
          '07_camvo.py','10_robustness.py','11_long_stream.py','14_scaling.py','15_selection_loss.py',
          '02_fallacy.py','13_further_data.py','17_curse.py']
REFERENCE_HASHES = {  # pre-migration sources, this Mac and the project's pinned environment
    'mmlupro':'ba5dc4f375d7f25ded80a1da6cf96eff3f3304469e4b416056b9a8896ba1dd5d',
    'headlines':'8b9664a25da4aeb6bfba38168ded8b7dd2ff76ca2751edb21c6ecb60ffd20500',
    'agnews':'812efbe3e29cb05bd9397779026c8be67ec395da0bba3ef97e10353541ebe499',
}


def namespace(source, scratch):
    ns = {'__name__':'__main__'}
    setup=source/'build/stages/00_setup.py'
    exec(compile(setup.read_text(),str(setup),'exec'),ns)
    for name in ['RESULTS','FIGURES','TABLES','DATA_SYN']:
        ns[name]=scratch/name;ns[name].mkdir(parents=True,exist_ok=True)
    skip={'GEN_TABLE7','LA_SUMMARY','LA_CONSTANTS','VAL_TABLE9','VAL_TABLE8','cv_GRID','cv_MATCHED','_done'}
    for stage in STAGES:
        path=source/'build/stages'/stage
        for node in ast.parse(path.read_text()).body:
            if isinstance(node,(ast.Import,ast.ImportFrom,ast.FunctionDef,ast.ClassDef)):
                exec(compile(ast.Module(body=[node],type_ignores=[]),str(path),'exec'),ns)
            elif isinstance(node,ast.Assign):
                names={n.id for n in ast.walk(node.targets[0]) if isinstance(n,ast.Name)}
                if names & skip: continue
                # Keep constants, without executing table generation or read-back cells.
                if any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in
                       {'val_tables','gen_table7','cv_finish','la_run_dataset','la_theory_constants'} for n in ast.walk(node)):
                    continue
                try: exec(compile(ast.Module(body=[node],type_ignores=[]),str(path),'exec'),ns)
                except NameError: pass
    return ns


def digest(value):
    h=hashlib.sha256()
    def visit(v):
        if isinstance(v,(list,tuple)):
            for x in v: visit(x)
        elif isinstance(v,np.ndarray):
            h.update(str((v.shape,str(v.dtype))).encode());h.update(v.tobytes())
        else: h.update(repr(v).encode())
    visit(value);return h.hexdigest()


def unchanged_outputs(ns):
    rng=np.random.default_rng(821); out={}
    for ds,L in [('mmlupro',10),('headlines',4),('agnews',4)]:
        T=37; M=5
        p=rng.integers(0,L+1,(M,T),dtype=np.int32);gt=rng.integers(0,L,T,dtype=np.int32)
        b=p[-1].copy();bc=b==gt;c=rng.uniform(.001,.01,(M,T));sub=np.array([0,1,2,3],np.int32)
        combos=np.array([[0,1,2],[1,2,3]],np.int32);call=c.sum(0)
        values=[]
        values.append(ns['la_block_kernel'](p,b,c[-1],c,combos,2,3,L+1,L))
        values.append(ns['la_deploy_kernel'](p,gt,b,bc,c[-1],c,sub,3,L+1,False,L))
        values.append(ns['rb_block_kernel'](p,b,c[-1],c,call,combos,2,3,L+1,L))
        values.append(ns['tl_pipeline_kernel'](p,gt,b,bc,c[-1],c,combos,2,3,L+1,L))
        pp=np.where(p.T==L,-1,p.T)
        values.append(ns['tl_inference'](pp,c.T,tuple(range(M)),.02,L,np.array([.8,.75,.7,.9,.85])))
        X=rng.normal(size=(T,3));outputs=[np.zeros(T),np.zeros(T,np.uint8),np.zeros(T,np.uint8),
                                       np.zeros(T,np.int8),np.zeros(T,np.uint8),np.zeros(T,np.uint8)]
        grid=np.geomspace(1e-9,64.,100)
        lo,hi=ns['cv_feasibility_table'](.8,grid,128.)
        ns['cv_camvo_run'](X,p.T,c.T,gt,b,L,M,.8,1,1.,.5,1.,2.,1e-6,0,M-1,0,grid,lo,hi,*outputs)
        values.append(outputs)
        real=ns['gen_load'](ds)
        values.append([real[k] for k in ['pred','cost','gt','correct','eq_s']])
        real=ns['cu_load'](ds)
        values.append([real[k] for k in ['pred_int','cost','gt_int','X']])
        out[ds]=digest(values)
    return out


def python_vote(d,sub,n,sequential):
    result=[]
    for t in range(len(d['codes'])):
        groups=[];cost=0.;calls=0;used=0
        for pos,m in enumerate(sub):
            cost+=d['cost'][t,m];used+=1
            if d['codes'][t,m]>=0:
                for g in groups:
                    r=g[0]
                    if d['codes'][t,m]!=d['codes'][t,r]: calls+=1;cost+=SMALL_JUDGE_COST
                    if d['same'][t,m,r]: g.append(m);break
                else: groups.append([m])
            best=max(groups,key=len) if groups else []
            if sequential and (len(best)>=n or len(best)+len(sub)-pos-1<n): break
        best=max(groups,key=len) if groups else []
        fallback=len(best)<n;winner=d['bench'] if fallback else best[0]
        if fallback: cost+=d['cost'][t,d['bench']]
        result.append((winner,fallback,cost,calls,used))
    return list(zip(*result))


def check_real():
    d=load_real(); select=[0,1,2,3,d['bench']];select=list(dict.fromkeys(select))
    assert d['agreement'][:,d['bench']].all()
    small={k:(v[:31] if isinstance(v,np.ndarray) and len(v)==len(d['codes']) else v) for k,v in d.items()}
    for size in range(1,5):
        for sub in itertools.combinations([j for j in select if j!=d['bench']],size):
            for n in range(size//2+1,size+1):
                for sequential in [False,True]:
                    actual=vote(small['codes'],small['same'],small['cost'],d['bench'],np.array(sub,np.int32),n,sequential)
                    expected=python_vote(small,sub,n,sequential)
                    for a,e in zip(actual,expected): np.testing.assert_allclose(a,e,rtol=0,atol=1e-15)
    # Nontransitive fixture: B~A, C~B, C!~A. A is the representative and must stay so.
    codes=np.array([[0,1,2,3]],np.int32);same=np.eye(4,dtype=bool)[None,:,:]
    same[0,0,1]=same[0,1,0]=same[0,1,2]=same[0,2,1]=True
    w,fb,cost,calls,used=vote(codes,same,np.ones((1,4)),3,np.array([0,1,2],np.int32),3,False)
    assert fb[0] and calls[0]==2 and used[0]==3
    # An identical normalized answer joins free; an unequal comparison before it is charged.
    reps=np.empty(5,np.int32);ng=0;total=0
    for v in [1,2,1,3,2]: ng,j=add_letter(reps,ng,v);total+=j
    assert ng==3 and total==4
    eq=letter_data(np.array([[0,0,1,-1],[2,2,2,2]],np.int32),np.array([0,2]),np.ones((2,4)),3,-1)
    extra=full_observation_extra(eq['codes'],3,-1)
    np.testing.assert_allclose(extra,[2*SMALL_JUDGE_COST+HAIKU_QUERY_COST,HAIKU_QUERY_COST])
    # Exhaust the independent-label pricing model, including abstentions and repeated labels.
    p=np.array([[.7,.6,.8]]);inv=np.array([[.1,.2,.05]])
    expected=0.
    for profile in itertools.product(range(4),repeat=3):
        prob=1.;reps=[];calls=0
        for j,label in enumerate(profile):
            prob*=([p[0,j],(1-p[0,j]-inv[0,j])/2,(1-p[0,j]-inv[0,j])/2,inv[0,j]][label])
            if label==3:continue
            for rep in reps:
                if rep==label:break
                calls+=1
            else:reps.append(label)
        expected+=prob*calls
    np.testing.assert_allclose(independent_calls(p,inv,3),[expected],rtol=0,atol=1e-14)
    combos=np.array([[0,1,2]],np.int32)
    for sequential in [False,True]:
        z=stats(small,combos,2,3,sequential)
        for k,n in enumerate([2,3]):
            w,fb,cost,calls,used=vote(small['codes'],small['same'],small['cost'],d['bench'],combos[0],n,sequential)
            expected=[small['correct'][np.arange(len(w)),w].sum(),
                (fb|small['agreement'][np.arange(len(w)),w]).sum(),cost.sum(),fb.sum(),
                ((~fb)&(~small['correct'][np.arange(len(w)),w])).sum(),calls.sum(),used.sum()]
            np.testing.assert_allclose(z[k,0],expected,rtol=0,atol=1e-12)
    return d


def smoke(ns,scratch,d):
    # Generator: one EM iteration, cost pools, a short draw, and the real bank evaluator.
    D=ns['gen_load']('nqopen')
    assert D['correct'].shape==d['correct'].shape  # generator letters vs recorded judges differ by design (README)
    assert np.allclose(D['cost'],d['cost'],rtol=0,atol=2e-16)
    fit=ns['gen_fit_em'](D,4.,1,verbose=False)
    for key in ['a','b','W','pi','omega','gam','delta_hat','trace']:
        assert np.isfinite(fit[key]).all(),key
    pools,_,_=ns['gen_build_pools'](D,fit['delta_hat'])
    syn=ns['gen_generate'](D,fit,False,19,pools=pools,n=400)
    path=scratch/'tiny.csv';ns['gen_write_csv'](D,syn,path)
    bench,bank=ns['gen_pipeline_bank'](D)
    ns['gen_eval_bank'](D,D['pred'],D['gt'],bench,bank[:8])
    # Use three candidates and the benchmark for short end-to-end runs.
    names=['nova-micro','nova-lite','gpt-4o-mini','gpt-4o-2024-08-06']
    frame=pd.read_csv(path);frame=frame[frame.model_name.isin(names)]
    frame.to_csv(path,index=False)
    ns['DATASETS']['nqopen']['syn_csv']=path
    ns['LA_BLOCK_M']=20;ns['LA_VERBOSE']=False
    ctx=ns['la_prepare_context']('nqopen')
    ns['la_prefix_stats'](ctx,20)
    summary,_,_=ns['la_run_alpha'](ctx,.8)
    assert summary['realized_protocol_benchmark_agreement_percent']>=80
    full=ns['rb_block_stats'](ctx,np.arange(ctx['T']))
    cmax,callc=ns['rb_cost_ranges'](ctx)
    assert np.max(ctx['call_full'])<=callc+1e-12
    ns['rb_simple_baselines'](ctx)
    gp=ns['rb_grid_params'](ctx['T'],len(full['A']),20)
    variants=[dict(name='test',rule='empirical',lookahead=True,gp=gp,checkpoints=list(gp['grid']),tested=list(gp['ladder']))]
    ns['rb_run_order'](ctx,19,variants,cmax,callc)
    ns['sl_context']('nqopen');ns['la_theory_constants']('nqopen')
    data=ns['tl_load_stream']('nqopen');ns['TL_HISTORY_STEP']=20;ns['TL_HISTORY_MAX']=20
    ns['TL_NUM_BUDGETS']=2;ns['TL_THETA_MAX']=30
    ns['tl_run_grid'](data,False);ns['tl_all_pipelines']('nqopen',data,False)
    # Cost kernels must agree on synthetic equality votes, across every team and threshold.
    for g in ctx['universe']['groups']:
        args=(ctx['pred_trans_local_full'],ctx['benchmark_pred_full'],ctx['benchmark_cost_full'],ctx['cost_local_full'])
        a,c,f=ns['la_block_kernel'](*args,g['combos_local'],g['n_start'],g['n_end'],27,26,SMALL_JUDGE_COST)
        ar,cr,_,_,fr=ns['rb_block_kernel'](*args,ctx['call_full'],g['combos_local'],g['n_start'],g['n_end'],27,26,SMALL_JUDGE_COST)
        at,ag,ct=ns['tl_pipeline_kernel'](args[0],ctx['gt_int'],args[1],ctx['benchmark_corr_full'],args[2],args[3],g['combos_local'],g['n_start'],g['n_end'],27,26,SMALL_JUDGE_COST)
        np.testing.assert_allclose(c,cr,rtol=0,atol=1e-12);np.testing.assert_allclose(c,ct,rtol=0,atol=1e-12)
        for j,sub in enumerate(g['combos_local']):
            for k,n in enumerate(range(g['n_start'],g['n_end']+1)):
                deploy=ns['la_deploy_kernel'](args[0],ctx['gt_int'],args[1],ctx['benchmark_corr_full'],args[2],args[3],sub,n,27,False,26,SMALL_JUDGE_COST)
                np.testing.assert_allclose(deploy[3],c[k,j],rtol=0,atol=1e-12)
                np.testing.assert_allclose(ag[k,j],a[k,j],rtol=0,atol=1e-5)
    real,synth,opts=ns['val_load_pair']('nqopen')
    # val_load_pair intersects against the tiny four-model stream.
    ns['val_evaluate_all'](real,synth,opts,'gpt-4o-2024-08-06')
    ns['val_pairwise'](real);ns['val_marginals'](real,synth);ns['val_error_nesting'](real)
    cu=ns['cu_load']('nqopen');chosen=[cu['models'].index(m) for m in names]
    cut=dict(cu,models=names,bench=3,T=31,pred_int=cu['pred_int'][:31,chosen],gt_int=cu['gt_int'][:31],
             cost=cu['cost'][:31,chosen],X=cu['X'][:31,chosen],judgments=load_real(names,range(1,32)))
    ns['cu_enumerate'](cut);ns['cu_enumerate'](ns['cu_agreement_data'](cut));ns['cu_effects'](cut)
    # CaMVo: its actual weighted vote charges the comparisons in chosen-member order.
    rng=np.random.default_rng(42);T=21;M=4;L=26
    pred=rng.integers(0,3,(T,M),dtype=np.int32);cost=rng.uniform(.001,.002,(T,M));gt=pred[:,0]
    X=rng.normal(size=(T,3));grid=np.geomspace(1e-9,64.,100)
    outputs=[]
    for jc in [0.,SMALL_JUDGE_COST]:
        lo,hi=ns['cv_feasibility_table'](0.,grid,128.)
        out=[np.zeros(T),np.zeros(T,np.uint8),np.zeros(T,np.uint8),np.zeros(T,np.int8),np.zeros(T,np.uint8),np.zeros(T,np.uint8)]
        ns['cv_camvo_run'](X,pred,cost,gt,pred[:,3],L,M,0.,M,1.,.5,1.,2.,1e-6,0,3,0,grid,lo,hi,*out,jc)
        outputs.append(out)
    for a,b in zip(outputs[0][1:],outputs[1][1:]): np.testing.assert_array_equal(a,b)
    assert (outputs[1][0]>=outputs[0][0]).all() and (outputs[1][0]>outputs[0][0]).any()
    ns['cv_CHIS']=[0.];ns['cv_KMINS']=[M];ns['cv_FEAS_GRID_N']=100
    prep=dict(syn=dict(pred=pred,cost=cost,gt=gt),K=M,n_labels=L,E_syn=X,bench_idx=3,
              cfg=ns['DATASETS']['nqopen'])
    ns['cv_sweep_order'](prep,np.arange(T))
    # One scaling order of a four-model fixture; exercise alias settings and selection
    # decomposition without fitting another generator or starting a full experiment.
    repeated=[]
    for j in range(50):
        block=frame.copy();block['query_number']+=400*j
        block['item_id']=block['item_id'].astype(str)+'_'+str(j);repeated.append(block)
    scale_path=ns['DATA_SYN']/'synthetic_nqopen_inv_20k_long.csv'
    pd.concat(repeated,ignore_index=True).to_csv(scale_path,index=False)
    ns['SC_NUM_ORDERS_OVERRIDE']=1
    runs=ns['sc_run']('nqopen',20000,1)
    ns['sc_load']('nqopen',20000)
    parts=ns['sl_decompose']('nqopen_20k',runs,'smoke')
    np.testing.assert_allclose(parts.overhead+parts.certification_gap+parts.selection_loss,parts.regret,rtol=0,atol=1e-8)
    assert parts.check_deployment.abs().max()<1e-8
    print('NQ smoke: real votes, generator, fidelity, curse/agreement, lookahead, robustness, simple procedures, ThriftLLM and CaMVo passed',flush=True)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--baseline-dir',type=Path);ap.add_argument('--output',type=Path)
    args=ap.parse_args();scratch=Path(tempfile.mkdtemp(prefix='nq_judge_tests_',dir='/private/tmp'))
    ns=namespace(ROOT,scratch/'current');hashes=unchanged_outputs(ns)
    if args.baseline_dir:
        old=namespace(args.baseline_dir,scratch/'baseline');reference=unchanged_outputs(old)
        assert hashes==reference,(hashes,reference)
    else:
        assert hashes==REFERENCE_HASHES,(hashes,REFERENCE_HASHES)
    print('non-NQ kernel hashes:',json.dumps(hashes),flush=True)
    d=check_real();smoke(ns,scratch,d)
    result=dict(non_nq_hashes=hashes,baseline_compared=bool(args.baseline_dir),nq_smoke='passed',scratch=str(scratch))
    if args.output: args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__': main()
