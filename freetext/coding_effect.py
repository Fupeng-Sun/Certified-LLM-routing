"""How far the labels of build_labels.py differ from the votes with the recorded judges.

On the 1,000 real questions, every ensemble (all teams of candidate models, all thresholds, all
members called) is evaluated twice: with the judges of Section 2 of the paper (judge in the vote
Qwen3.5-9B, judge of the agreement Claude Haiku 5.5, correctness by Claude Opus 5.5) and with the
labels that the generator is fitted to (equality of labels as the judge). Writes
results/nqopen/validation/coding_effect.json with the distribution over ensembles of the
differences (labels minus judges) in agreement, accuracy, fallback rate and mean cost, and the
agreement of the judge of the agreement and of the judge in the vote with Claude Opus 5.5 on
whether a candidate answer is the same as that of the benchmark model.
"""
import itertools, json, sys
from pathlib import Path
import numpy as np
import pandas as pd
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import BENCHMARK, RAW, load_answers, normalize
from evaluate import load_judge
from judging import load_real, letter_data, stats, query_order

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results" / "nqopen" / "validation" / "coding_effect.json"


def judge_concordance():
    import build_labels as bl
    models, ids, A, _ = load_answers()
    O = load_judge("claude-opus-5-5")
    H = {json.loads(l)["id"]: json.loads(l) for l in open(RAW.parent / "agreement_judge_claude-haiku-5-5_cli.jsonl")}
    small = {(r["id"], r["a"], r["b"]): r["same"] for r in map(json.loads, open(RAW.parent / "small_judge_qwen3.5_9b.jsonl"))}
    aux = [m for m in models if m not in bl.DROP and m != BENCHMARK]
    n = ho = qo = 0
    seen = set()
    for i in ids:
        nb = normalize(A[i][BENCHMARK])
        for m in aux:
            a = normalize(A[i][m])
            if not a or not nb or a == nb or (i, a) in seen:
                continue
            seen.add((i, a))
            o = O[i]["answers"][a]["same"]
            ho += H[i]["answers"][a]["same"] == o
            qo += small[(i, min(a, nb), max(a, nb))] == o
            n += 1
    return dict(distinct_answers=n, haiku_equals_opus=ho / n, qwen_equals_opus=qo / n)


def main():
    df = pd.read_csv(RAW.parent / "nqopen_16models_long.csv.gz", keep_default_na=False)
    names = sorted(df.model_name.unique())
    bench = names.index("gpt-4o-2024-08-06")
    real = load_real(names)
    meta = df.drop_duplicates("query_number").set_index("query_number").sort_index()
    piv = lambda col: df.pivot(index="query_number", columns="model_name", values=col).loc[meta.index, names]
    letters = sorted({x for x in df.predicted_option.unique() if x != "INVALID"} | set(df.ground_truth_option.unique()))
    enc = {v: k for k, v in enumerate(letters)}
    pred = piv("predicted_option").map(lambda x: enc.get(x, len(letters))).to_numpy(np.int32)
    gt = meta.ground_truth_option.map(enc).to_numpy(np.int32)
    lab = letter_data(pred, gt, real["cost"], bench, len(letters))
    aux = [j for j in range(len(names)) if j != bench]
    prices = {n: (0, 0) for n in names}
    T = len(gt)
    rows = []
    for size in range(1, len(aux) + 1):
        combos = np.array(list(itertools.combinations(aux, size)), np.int32)
        zr = stats(real, combos, size // 2 + 1, size)
        zl = stats(lab, combos, size // 2 + 1, size)
        for k in range(zr.shape[0]):
            rows.append(np.stack([np.full(len(combos), size), (zl[k, :, 1] - zr[k, :, 1]) / T * 100,
                                  (zl[k, :, 0] - zr[k, :, 0]) / T * 100, (zl[k, :, 3] - zr[k, :, 3]) / T * 100,
                                  (zl[k, :, 2] - zr[k, :, 2]) / T, zr[k, :, 1] / T * 100], 1))
    R = np.concatenate(rows)
    q = lambda x: {p: float(np.percentile(x, p)) for p in (0, 5, 25, 50, 75, 95, 100)}
    out = dict(ensembles=int(len(R)),
               agreement_gap_pp=dict(mean=float(R[:, 1].mean()), quantiles=q(R[:, 1])),
               accuracy_gap_pp=dict(mean=float(R[:, 2].mean()), quantiles=q(R[:, 2])),
               fallback_gap_pp=dict(mean=float(R[:, 3].mean()), quantiles=q(R[:, 3])),
               mean_cost_gap_usd=dict(mean=float(R[:, 4].mean()), quantiles=q(R[:, 4])),
               share_agreement_gap_below_1pp=float((np.abs(R[:, 1]) < 1).mean()),
               single_models=dict(agreement_gap_pp=q(R[R[:, 0] == 1, 1]), accuracy_gap_pp=q(R[R[:, 0] == 1, 2])),
               judges=judge_concordance())
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
