"""Quick evaluation of the free-text task on the 1,000 real questions (no generator, no
stream): judge agreement, per-model agreement and accuracy, independence statistics, and
the cheapest ensembles (teams of up to five auxiliary models) that reach a given agreement."""
import itertools, json, sys
from collections import defaultdict
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from common import BENCHMARK, RAW, load_answers, normalize

PRICE = {'openai_gpt-4o-2024-08-06': (2.5, 10), 'anthropic_claude-3-5-sonnet-20241022': (3, 15),
         'google_gemini-1.5-pro-002': (1.25, 5), 'google_gemini-2.0-flash-exp': (0.10, 0.40),
         'google_gemini-1.5-flash-002': (0.075, 0.30), 'meta_llama-3.1-405b-instruct-turbo': (3.5, 3.5),
         'meta_llama-3.3-70b-instruct-turbo': (0.88, 0.88), 'meta_llama-3.1-8b-instruct-turbo': (0.18, 0.18),
         'deepseek-ai_deepseek-v3': (0.27, 1.10), 'qwen_qwen2.5-72b-instruct-turbo': (1.2, 1.2),
         'qwen_qwen2.5-7b-instruct-turbo': (0.3, 0.3), 'mistralai_mistral-large-2407': (2, 6),
         'mistralai_open-mistral-nemo-2407': (0.15, 0.15), 'openai_gpt-4o-mini-2024-07-18': (0.15, 0.6),
         'amazon_nova-pro-v1:0': (0.8, 3.2), 'amazon_nova-lite-v1:0': (0.06, 0.24),
         'amazon_nova-micro-v1:0': (0.035, 0.14), 'google_gemma-2-9b-it': (0.3, 0.3), 'ai21_jamba-1.5-mini': (0.2, 0.4)}
JUDGE_PRICE = {"claude-opus-5-5": (4, 20), "claude-haiku-5-5": (0.10, 0.50)}


def load_judge(model):
    out = {}
    for line in open(RAW.parent / f"frontier_judge_{model}_cli.jsonl"):
        r = json.loads(line)
        out[r["id"]] = r
    return out


def verdict(J, i, n, nb):
    """(same as benchmark, correct) for normalized answer n of question i."""
    r = J[i]
    if n == nb:
        return True, r["benchmark_correct"]
    a = r["answers"].get(n)
    return (a["same"], a["correct"]) if a else (None, None)


def main():
    # The paper's sixteen-model pool. Every team is grouped independently.
    from freetext.judging import load_real, stats, query_order, full_observation_extra
    from freetext.build_labels import NAME
    d = load_real(); models=d["models"]; bench=d["bench"]; T=len(d["codes"])
    price={v[0]:PRICE[k] for k,v in NAME.items()}
    aux=[j for j in query_order(models,price,(1900.,6.)) if j != bench]
    print("model, bare model USD/query, Haiku agreement, Opus accuracy, invalid")
    for j,m in enumerate(models):
        print(f"{m}, {d['cost'][:,j].mean():.8f}, {d['agreement'][:,j].mean():.3f}, "
              f"{d['correct'][:,j].mean():.3f}, {(d['codes'][:,j]<0).mean():.3f}")
    X=d["correct"].astype(float); p=X.mean(0); M=len(models)
    phi=np.corrcoef(X.T)[np.triu_indices(M,1)]
    dist=np.zeros(M+1);dist[0]=1
    for pk in p:
        new=dist*(1-pk);new[1:]+=dist[:-1]*pk;dist=new
    print(f"independence: phi>0 {(phi>0).mean():.3f}, median {np.median(phi):.3f}; "
          f"strict majority wrong {(X.sum(1)<M/2).mean():.3f} vs {dist[:(M-1)//2+1].sum():.4f}")
    ensembles=[]
    for size in range(1,6):
        combos=np.array(list(itertools.combinations(aux,size)),np.int32)
        z=stats(d,combos,size//2+1,size,True)
        for k,n in enumerate(range(size//2+1,size+1)):
            for c,sub in enumerate(combos):
                ensembles.append((z[k,c,1]/T,z[k,c,2]/T,z[k,c,3]/T,sub,n))
    full=(d["cost"].sum(1)+full_observation_extra(d["codes"],bench,-1)).mean()
    print(f"full observation USD/query (all models, all unequal candidate pairs, batched Haiku): {full:.8f}")
    for alpha in (.80,.85,.90,.95,.97):
        feas=[e for e in ensembles if e[0]>=alpha]
        if not feas:
            print(f"{alpha:.2f}: benchmark alone");continue
        best=min(feas,key=lambda e:e[1])
        print(f"{alpha:.2f}: agreement {best[0]:.3f}, mean USD {best[1]:.8f}, "
              f"fallback {best[2]:.3f}, n={best[4]}, members={[models[j] for j in best[3]]}")


if __name__ == "__main__":
    main()
