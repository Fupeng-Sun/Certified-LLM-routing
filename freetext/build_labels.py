"""Turns the free-text answers into the long format of the classification tasks.

For each question, the answers are grouped into labels:
  * the benchmark's label: the answer of GPT-4o and every auxiliary answer that the
    algorithm's judge (Claude Haiku 5.5) finds to mean the same thing;
  * the remaining answers, in the order of the price of their models, join the label of the
    first earlier answer that the small judge (Qwen3.5-9B) finds to mean the same thing, or
    open a new label;
  * an empty answer is invalid.
The true label is the benchmark's label if the reference judge (Claude Opus 5.5) finds the
benchmark answer correct, otherwise the label with the most answers that Opus finds correct,
otherwise a label that no model gave. Labels are mapped to letters by a random permutation
of 26 letters per question, so that the letters carry no information.
Every auxiliary call is charged one call of the small judge (SMALL_JUDGE_COST).

Writes data/raw/freetext/nqopen_16models_long.csv.gz and prints how well the labels
reproduce the judgments.
"""
import gzip, io, json, sys
from pathlib import Path
import numpy as np
import pandas as pd
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import BENCHMARK, RAW, load_answers, load_instances, normalize
from evaluate import PRICE, load_judge

LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
DROP = {"meta_llama-3.1-405b-instruct-turbo", "anthropic_claude-3-5-sonnet-20241022", "mistralai_mistral-large-2407"}
NAME = {  # HELM name -> model name, family (provider line), provider
    "openai_gpt-4o-2024-08-06": ("gpt-4o-2024-08-06", "OpenAI", "OpenAI"),
    "openai_gpt-4o-mini-2024-07-18": ("gpt-4o-mini", "OpenAI", "OpenAI"),
    "google_gemini-1.5-pro-002": ("gemini-1.5-pro-002", "Gemini", "Google"),
    "google_gemini-1.5-flash-002": ("gemini-1.5-flash-002", "Gemini", "Google"),
    "google_gemini-2.0-flash-exp": ("gemini-2.0-flash", "Gemini", "Google"),
    "google_gemma-2-9b-it": ("gemma-2-9b-it", "Gemma", "Google"),
    "meta_llama-3.3-70b-instruct-turbo": ("Llama-3.3-70B-Instruct-Turbo", "Meta", "Meta"),
    "meta_llama-3.1-8b-instruct-turbo": ("Llama-3.1-8B-Instruct-Turbo", "Meta", "Meta"),
    "qwen_qwen2.5-72b-instruct-turbo": ("Qwen2.5-72B-Instruct-Turbo", "Qwen", "Alibaba"),
    "qwen_qwen2.5-7b-instruct-turbo": ("Qwen2.5-7B-Instruct-Turbo", "Qwen", "Alibaba"),
    "deepseek-ai_deepseek-v3": ("deepseek-v3", "DeepSeek", "DeepSeek"),
    "amazon_nova-pro-v1:0": ("nova-pro", "Nova", "Amazon"),
    "amazon_nova-lite-v1:0": ("nova-lite", "Nova", "Amazon"),
    "amazon_nova-micro-v1:0": ("nova-micro", "Nova", "Amazon"),
    "mistralai_open-mistral-nemo-2407": ("mistral-nemo", "Mistral", "Mistral"),
    "ai21_jamba-1.5-mini": ("jamba-1.5-mini", "Jamba", "AI21"),
}
OUT = RAW.parent / "nqopen_16models_long.csv.gz"
# one call of the small judge per auxiliary answer (93 tokens of Qwen3.5-9B, priced like the
# 7-9B models of the pool at $0.30 per million tokens): part of the cost of every auxiliary call
SMALL_JUDGE_COST = 2.81e-5


def main():
    models, ids, A, S = load_answers()
    models = [m for m in models if m not in DROP]
    aux = [m for m in models if m != BENCHMARK]
    inst = load_instances()
    H, O = load_judge("claude-haiku-5-5"), load_judge("claude-opus-5-5")
    small = {}
    for line in open(RAW.parent / "small_judge_qwen3.5_9b.jsonl"):
        r = json.loads(line)
        small[(r["id"], r["a"], r["b"])] = r["same"]

    def ssame(i, a, b):
        return a == b or small[(i, min(a, b), max(a, b))]

    def cost(i, m):
        s = S[i][m]
        ot = s["num_output_tokens"] or max(1, len(A[i][m]) / 4)
        return (s["num_prompt_tokens"] * PRICE[m][0] + ot * PRICE[m][1]) / 1e6

    order = sorted(aux, key=lambda m: np.mean([cost(i, m) for i in ids]))
    rng = np.random.default_rng(2026)
    rows = []
    n_multi_correct = n_unseen = acc_lab = acc_opus = 0
    for q, i in enumerate(ids):
        nb = normalize(A[i][BENCHMARK])
        label = {BENCHMARK: 0}
        reps = []  # (label index, normalized representative) of the labels other than 0
        for m in order:
            n = normalize(A[i][m])
            if not n:
                label[m] = None
                continue
            if n == nb or H[i]["answers"].get(n, {}).get("same"):
                label[m] = 0
                continue
            for li, r in reps:
                if ssame(i, n, r):
                    label[m] = li
                    break
            else:
                reps.append((len(reps) + 1, n))
                label[m] = len(reps)
        # true label from the reference judge
        def opus_correct(m):
            n = normalize(A[i][m])
            if not n:
                return False
            return O[i]["benchmark_correct"] if n == nb else O[i]["answers"][n]["correct"]
        n_labels = len(reps) + 1
        if O[i]["benchmark_correct"]:
            gt = 0
        else:
            votes = np.zeros(n_labels)
            for m in aux:
                if label[m] is not None and opus_correct(m):
                    votes[label[m]] += 1
            gt = int(votes.argmax()) if votes.max() > 0 else n_labels
            n_unseen += votes.max() == 0
        correct_labels = {label[m] for m in models if label[m] is not None and opus_correct(m)}
        n_multi_correct += len(correct_labels) > 1
        perm = rng.permutation(26)
        letter = lambda l: LETTERS[perm[l]]
        for m in models:
            nm, fam, prov = NAME[m]
            pred = "INVALID" if label[m] is None else letter(label[m])
            ok = int(label[m] is not None and label[m] == gt)
            acc_lab += ok; acc_opus += opus_correct(m)
            rows.append(dict(item_id=f"nqo_{q + 1:06d}", query_number=q + 1, subject="Natural Questions",
                             ground_truth_option=letter(gt), question_text=inst[i][1], model_id=nm,
                             model_name=nm, family=fam, provider=prov, predicted_option=pred,
                             raw_answer=A[i][m], is_correct=ok, is_invalid=int(label[m] is None),
                             prompt_tokens=S[i][m]["num_prompt_tokens"],
                             completion_tokens=S[i][m]["num_output_tokens"] or None,
                             total_cost_usd=cost(i, m) + (SMALL_JUDGE_COST if m != BENCHMARK else 0.0),
                             helm_instance_id=i))
    df = pd.DataFrame(rows)
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode="wb", mtime=0) as gz:
        gz.write(df.to_csv(index=False, float_format="%.17g").encode())
    OUT.write_bytes(buf.getvalue())
    N = len(df)
    print(f"wrote {OUT.name}: {df.item_id.nunique()} questions, {df.model_name.nunique()} models")
    print(f"accuracy over all answers: labels {acc_lab / N:.3f}, Opus {acc_opus / N:.3f}")
    print(f"questions with more than one correct label: {n_multi_correct}; true label given by no model: {n_unseen}")
    print(f"labels per question: max {df.groupby('item_id').predicted_option.nunique().max()}")
    acc = df.groupby("model_name").is_correct.mean().sort_values()
    print(acc.round(3).to_string())


if __name__ == "__main__":
    main()
