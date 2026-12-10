"""Quick evaluation of the free-text task on the 1,000 real questions (no generator, no
stream): judge agreement, per-model agreement and accuracy, independence statistics, and
the cheapest ensembles (teams of up to five auxiliary models) that reach a given agreement."""
import itertools, json, sys
from collections import defaultdict
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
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
    models, ids, A, S = load_answers()
    aux = [m for m in models if m != BENCHMARK]
    O, H = load_judge("claude-opus-5-5"), load_judge("claude-haiku-5-5")
    ids = [i for i in ids if i in O and i in H]
    small = {}
    for line in open(RAW.parent / "small_judge_qwen3.5_9b.jsonl"):
        r = json.loads(line)
        small[(r["id"], r["a"], r["b"])] = r["same"]

    def ssame(i, a, b):
        if a == b:
            return True
        return small.get((i, min(a, b), max(a, b)))

    Q, K = len(ids), len(aux)
    N = {i: {m: normalize(A[i][m]) for m in models} for i in ids}
    cost = np.zeros((Q, len(models)))
    for q, i in enumerate(ids):
        for k, m in enumerate(models):
            s = S[i][m]
            ot = s["num_output_tokens"] or max(1, len(A[i][m]) / 4)
            cost[q, k] = (s["num_prompt_tokens"] * PRICE[m][0] + ot * PRICE[m][1]) / 1e6
    mc = dict(zip(models, cost.mean(0)))

    # 1. judges
    agreeO = np.zeros((Q, K), bool); agreeH = np.zeros((Q, K), bool); corrO = np.zeros((Q, len(models)), bool)
    valid = np.zeros((Q, K), bool)
    hs = os_ = sm = tot = 0
    hc = oc = 0
    for q, i in enumerate(ids):
        nb = N[i][BENCHMARK]
        for k, m in enumerate(models):
            n = N[i][m]
            if not n:
                continue
            so, co = verdict(O, i, n, nb); sh, ch = verdict(H, i, n, nb)
            corrO[q, k] = bool(co)
            if m == BENCHMARK:
                continue
            ka = aux.index(m)
            valid[q, ka] = True
            agreeO[q, ka] = bool(so); agreeH[q, ka] = bool(sh)
            if so is not None and sh is not None:
                tot += 1; hs += so == sh; hc += co == ch
                s_small = ssame(i, n, nb)
                if s_small is not None:
                    sm += s_small == so
    print(f"answers judged: {tot}; Haiku = Opus on 'same': {hs / tot:.3f}, on 'correct': {hc / tot:.3f}; "
          f"small judge = Opus on 'same': {sm / tot:.3f}")
    print(f"Opus: benchmark accuracy {corrO[:, models.index(BENCHMARK)].mean():.3f}")
    print("\nmodel, cost/query, agreement with GPT-4o (Opus / Haiku), accuracy (Opus), invalid")
    for k, m in sorted(enumerate(aux), key=lambda x: -mc[x[1]]):
        print(f"  {m:40s} {mc[m]:.5f}  {agreeO[:, k].mean():.3f} / {agreeH[:, k].mean():.3f}  "
              f"{corrO[:, models.index(m)].mean():.3f}  {1 - valid[:, k].mean():.3f}")

    # 2. independence (Opus correctness, all nineteen models)
    X = corrO.astype(float)
    p = X.mean(0)
    C = np.corrcoef(X.T)
    iu = np.triu_indices(len(models), 1)
    phi = C[iu]
    M = len(models)
    wrong_major = (X.sum(1) <= M // 2).mean()
    dist = np.zeros(M + 1); dist[0] = 1
    for pk in p:
        new = dist * (1 - pk)
        new[1:] += dist[:-1] * pk
        dist = new
    ind_major = dist[:M // 2 + 1].sum()
    print(f"\nindependence: acc {p.min():.2f}-{p.max():.2f}, phi>0 {np.mean(phi > 0):.2f}, median phi {np.median(phi):.2f}, "
          f"majority wrong {wrong_major:.3f} vs {ind_major:.4f} under independence, "
          f"all wrong {(X.sum(1) == 0).mean():.3f} vs {np.prod(1 - p):.2e}")

    # 3. labels per question by the small judge (greedy in price order) and ensembles
    order = sorted(range(K), key=lambda k: mc[aux[k]])
    lab = -np.ones((Q, K), int)
    for q, i in enumerate(ids):
        reps = []
        for k in order:
            n = N[i][aux[k]]
            if not n:
                continue
            for li, r in enumerate(reps):
                if ssame(i, n, r):
                    lab[q, k] = li; break
            else:
                reps.append(n); lab[q, k] = len(reps) - 1
    c_aux = cost[:, [models.index(m) for m in aux]]
    c0 = cost[:, models.index(BENCHMARK)]
    small_call = 60 * 0.10 / 1e6  # one small-judge call, Qwen3.5-9B priced at about $0.10 per million tokens

    def evaluate(team, agree):
        team = sorted(team, key=lambda k: mc[aux[k]])
        res = {}
        for n in range(1, len(team) + 1):
            counts = np.zeros((Q, K), int)
            decided = np.full(Q, -2); cst = np.zeros(Q)
            for l, k in enumerate(team):
                act = decided == -2
                cst[act] += c_aux[act, k] + small_call * l
                v = act & (lab[:, k] >= 0)
                counts[np.where(v)[0], lab[v, k]] += 1
                win = act & (counts.max(1) >= n)
                decided[win] = counts[win].argmax(1)
                rem = len(team) - l - 1
                fb = act & ~win & (counts.max(1) + rem < n)
                decided[fb] = -1
            decided[decided == -2] = -1
            fbm = decided == -1
            cst[fbm] += c0[fbm]
            ag = np.ones(Q, bool)
            for q in np.where(~fbm)[0]:
                k = next(k for k in team if lab[q, k] == decided[q])
                ag[q] = agree[q, k]
            res[n] = (ag.mean(), cst.mean(), fbm.mean())
        return res

    for name, pool in [("all 18 auxiliaries", range(K)),
                       ("15 auxiliaries (without the three dearer than GPT-4o)",
                        [k for k in range(K) if mc[aux[k]] < mc[BENCHMARK]])]:
        pool = list(pool)
        ens = []
        for size in range(1, 6):
            for team in itertools.combinations(pool, size):
                for n, (ag, cs, fb) in evaluate(team, agreeH).items():
                    ens.append((ag, cs, fb, team, n))
        full = c_aux[:, pool].sum(1).mean() + c0.mean()
        jcost = (700 * JUDGE_PRICE["claude-haiku-5-5"][0] + 340 * JUDGE_PRICE["claude-haiku-5-5"][1]) / 1e6
        print(f"\n{name}: full observation {full:.4f}/query (+ Haiku judge {jcost:.5f}), benchmark {c0.mean():.4f}")
        for alpha in (0.80, 0.85, 0.90, 0.95, 0.97):
            feas = [e for e in ens if e[0] >= alpha]
            best = min(feas, key=lambda e: e[1])
            T, m = 50000, 4000
            total = m * (full + jcost) + (T - m) * best[1]
            print(f"  alpha {alpha:.2f}: cheapest {best[1]:.5f}/query ({best[1] / c0.mean():.2f} of benchmark), "
                  f"agreement {best[0]:.3f}, fallback {best[2]:.2f}, n={best[4]}, team={[aux[k].split('_', 1)[1] for k in best[3]]}; "
                  f"T=50k with 4,000 explored: {total / (T * c0.mean()):.2f} of benchmark")


if __name__ == "__main__":
    main()
