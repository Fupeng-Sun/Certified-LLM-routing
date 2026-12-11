"""Judge of the agreement: for every question, decides for each distinct candidate answer
whether it gives the same answer to the question as the benchmark model (GPT-4o).

Unlike frontier_judge.py, the judge sees only what it would see in deployment: the passage,
the question, the benchmark answer and the candidate answers (no reference answers), and it
decides agreement only (correctness stays with the reference judge of frontier_judge.py).

  python freetext/agreement_judge.py --cli 4                 # all questions, 4 workers, resumes
  python freetext/agreement_judge.py --cli 4 --ids ids.txt   # only the questions listed (pilot)
"""
import argparse, json, os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import BENCHMARK, RAW, load_answers, load_instances, normalize

MODEL = os.environ.get("JUDGE_MODEL", "claude-haiku-5-5")
OUT = RAW.parent / f"agreement_judge_{MODEL}_cli.jsonl"

INSTRUCTIONS = """Several language models answered a reading-comprehension question about the passage below. Decide for every numbered answer whether it gives the same answer to the question as the benchmark answer.

Two answers give the same answer if a person who asked the question would learn the same thing from either of them: they refer to the same entity, value, date, place, person or fact. Differences in wording, spelling, abbreviation, units or formatting do not matter. Extra detail, context or explanation does not matter either, and neither does a more complete or more precise statement of the same answer (for example "Marie Curie" and "the physicist Marie Curie, in 1903").

Two answers do not give the same answer if they refer to different entities, values, dates or facts, if one contradicts the other, or if one of them leaves out or adds an element that the question asks for (for example a list against one of its items when the question asks for all of them). Do not judge whether an answer is correct; judge only whether it gives the same answer as the benchmark answer. Judge each answer on its own."""

SCHEMA = {
    "type": "object",
    "properties": {
        "answers": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {"number": {"type": "integer"}, "same_as_benchmark": {"type": "boolean"}},
                "required": ["number", "same_as_benchmark"],
                "additionalProperties": False,
            },
        },
    },
    "required": ["answers"],
    "additionalProperties": False,
}
SYSTEM = "You are a careful grader. Answer only with the requested JSON."


def items():
    models, ids, A, _ = load_answers()
    inst = load_instances()
    for i in ids:
        passage, question, _gold = inst[i]
        bench = A[i][BENCHMARK]
        nb = normalize(bench)
        reps = {}
        for m in models:
            n = normalize(A[i][m])
            if n and n != nb and n not in reps:
                reps[n] = A[i][m]
        listed = sorted(reps)
        if not listed:
            continue
        lines = "\n".join(f"{k + 1}. {reps[n]}" for k, n in enumerate(listed))
        prompt = (f"{INSTRUCTIONS}\n\n<passage>\n{passage}\n</passage>\n\n"
                  f"Question: {question}\n\nBenchmark answer: {bench}\n\nNumbered answers:\n{lines}")
        yield i, prompt, listed


def cli_one(item):
    import subprocess
    i, prompt, listed = item
    cmd = ["claude", "-p", "--model", MODEL, "--effort", "low", "--system-prompt", SYSTEM, "--tools", "",
           "--json-schema", json.dumps(SCHEMA), "--output-format", "json", "--no-session-persistence"]
    try:
        r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=600)
        d = json.loads(r.stdout)
        data = d["structured_output"]
    except Exception as e:
        return None, f"{i}: {type(e).__name__} {r.stdout[-300:] if 'r' in locals() else ''}"
    by_num = {a["number"]: a for a in data["answers"]}
    u = d["modelUsage"].get(MODEL, {})
    return {"id": i,
            "answers": {n: {"same": by_num[k + 1]["same_as_benchmark"]} for k, n in enumerate(listed) if k + 1 in by_num},
            "missing": [n for k, n in enumerate(listed) if k + 1 not in by_num],
            "prompt_chars": len(prompt),
            "input_tokens": u.get("inputTokens", 0) + u.get("cacheCreationInputTokens", 0) + u.get("cacheReadInputTokens", 0),
            "output_tokens": u.get("outputTokens"), "list_cost_usd": u.get("costUSD")}, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cli", type=int, default=4)
    ap.add_argument("--ids", default="")
    args = ap.parse_args()
    from concurrent.futures import ThreadPoolExecutor
    all_items = list(items())
    if args.ids:
        keep = set(Path(args.ids).read_text().split())
        all_items = [it for it in all_items if it[0] in keep]
    done = {json.loads(l)["id"] for l in open(OUT)} if OUT.exists() else set()
    todo = [it for it in all_items if it[0] not in done]
    print(f"{len(done)} done, {len(todo)} to go", flush=True)
    fails = 0
    with open(OUT, "a") as f, ThreadPoolExecutor(args.cli) as ex:
        for k, (rec, err) in enumerate(ex.map(cli_one, todo)):
            if rec:
                f.write(json.dumps(rec) + "\n"); f.flush()
            else:
                fails += 1
                print("failed", err, flush=True)
                if fails >= 20:
                    print("too many failures; stopping", flush=True)
                    ex.shutdown(cancel_futures=True)
                    break
            if k % 25 == 0:
                print(k, "/", len(todo), flush=True)
    print("finished pass; failures:", fails, flush=True)


if __name__ == "__main__":
    main()
