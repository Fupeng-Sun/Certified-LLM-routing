"""Frontier judge: for every question, decides for each distinct answer of the nineteen
models whether it means the same as the answer of the benchmark model (GPT-4o) and
whether it is correct. Uses Claude through the Message Batches API.

Needs Python >= 3.10 with the `anthropic` package and a credential (`ant auth login` or
ANTHROPIC_API_KEY).
  python freetext/frontier_judge.py --pilot 5     # synchronous calls, prints the judgments
  python freetext/frontier_judge.py --submit      # submits one batch for all questions
  python freetext/frontier_judge.py --collect     # waits for the batch, writes the results
  python freetext/frontier_judge.py --cli 4       # instead: Claude Code CLI (`claude -p`), 4 workers,
                                                  # resumes from the output file
"""
import argparse, json, os, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import BENCHMARK, RAW, load_answers, load_instances, normalize

MODEL = os.environ.get("JUDGE_MODEL", "claude-opus-5-5")
OUT = RAW.parent / f"frontier_judge_{MODEL}.jsonl"
BATCH_FILE = RAW.parent / f"frontier_judge_{MODEL}_batch.txt"

INSTRUCTIONS = """You are grading short answers to a reading-comprehension question. The question was asked about the passage below, and several language models answered it.

Two answers mean the same thing if each of them, read as an answer to this question, implies the other: they name the same entity, value, date or fact. Differences in wording, spelling, abbreviation, units or formatting do not matter, and neither does extra detail that does not change the answer. If one answer is clearly more specific or more general than the other (for example a year against a full date of a different year, or a list against one of its items), they do not mean the same thing.

An answer is correct if it agrees with one of the reference answers, read in the light of the passage. A reference answer may be one of several acceptable answers.

For every numbered answer, decide (1) whether it means the same thing as the benchmark answer, and (2) whether it is correct. Judge each answer on its own."""

SCHEMA = {
    "type": "object",
    "properties": {
        "benchmark_correct": {"type": "boolean"},
        "answers": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "number": {"type": "integer"},
                    "same_as_benchmark": {"type": "boolean"},
                    "correct": {"type": "boolean"},
                },
                "required": ["number", "same_as_benchmark", "correct"],
                "additionalProperties": False,
            },
        },
    },
    "required": ["benchmark_correct", "answers"],
    "additionalProperties": False,
}


def items():
    """Per question: the prompt and the list of distinct non-benchmark answers it numbers."""
    models, ids, A, _ = load_answers()
    inst = load_instances()
    for i in ids:
        passage, question, gold = inst[i]
        bench = A[i][BENCHMARK]
        nb = normalize(bench)
        reps = {}
        for m in models:
            n = normalize(A[i][m])
            if n and n != nb and n not in reps:
                reps[n] = A[i][m]
        listed = sorted(reps)
        lines = "\n".join(f"{k + 1}. {reps[n]}" for k, n in enumerate(listed)) or "(none)"
        prompt = (f"{INSTRUCTIONS}\n\n<passage>\n{passage}\n</passage>\n\n"
                  f"Question: {question}\n\nReference answers: {' | '.join(gold)}\n\n"
                  f"Benchmark answer: {bench}\n\nNumbered answers:\n{lines}")
        yield i, prompt, listed


def params(prompt):
    return {
        "model": MODEL,
        "max_tokens": 16000,
        "output_config": {"effort": "low", "format": {"type": "json_schema", "schema": SCHEMA}},
        "messages": [{"role": "user", "content": prompt}],
    }


def record(i, listed, msg):
    text = next((b.text for b in msg.content if b.type == "text"), "")
    data = json.loads(text)
    by_num = {a["number"]: a for a in data["answers"]}
    return {"id": i, "benchmark_correct": data["benchmark_correct"],
            "answers": {n: {"same": by_num[k + 1]["same_as_benchmark"], "correct": by_num[k + 1]["correct"]}
                        for k, n in enumerate(listed) if k + 1 in by_num},
            "missing": [n for k, n in enumerate(listed) if k + 1 not in by_num],
            "input_tokens": msg.usage.input_tokens, "output_tokens": msg.usage.output_tokens,
            "stop_reason": msg.stop_reason}


CLI_OUT = RAW.parent / f"frontier_judge_{MODEL}_cli.jsonl"
SYSTEM = "You are a careful grader. Answer only with the requested JSON."


def cli_one(item):
    import subprocess
    i, prompt, listed = item
    cmd = ["claude", "-p", "--model", MODEL, "--effort", "low", "--system-prompt", SYSTEM, "--tools", "",
           "--json-schema", json.dumps(SCHEMA), "--output-format", "json", "--no-session-persistence"]
    try:
        r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=600)
        d = json.loads(r.stdout)
        data = d["structured_output"]
    except Exception as e:  # rate limit, timeout or malformed output: left for the next pass
        return None, f"{i}: {type(e).__name__} {r.stdout[-300:] if 'r' in locals() else ''}"
    by_num = {a["number"]: a for a in data["answers"]}
    u = d["modelUsage"].get(MODEL, {})
    return {"id": i, "benchmark_correct": data["benchmark_correct"],
            "answers": {n: {"same": by_num[k + 1]["same_as_benchmark"], "correct": by_num[k + 1]["correct"]}
                        for k, n in enumerate(listed) if k + 1 in by_num},
            "missing": [n for k, n in enumerate(listed) if k + 1 not in by_num],
            "input_tokens": u.get("inputTokens", 0) + u.get("cacheCreationInputTokens", 0) + u.get("cacheReadInputTokens", 0),
            "output_tokens": u.get("outputTokens"), "list_cost_usd": u.get("costUSD")}, None


def run_cli(all_items, workers):
    from concurrent.futures import ThreadPoolExecutor
    done = set()
    if CLI_OUT.exists():
        done = {json.loads(l)["id"] for l in open(CLI_OUT)}
    todo = [it for it in all_items if it[0] not in done]
    print(f"{len(done)} done, {len(todo)} to go", flush=True)
    fails = 0
    with open(CLI_OUT, "a") as f, ThreadPoolExecutor(workers) as ex:
        for k, (rec, err) in enumerate(ex.map(cli_one, todo)):
            if rec:
                f.write(json.dumps(rec) + "\n"); f.flush()
            else:
                fails += 1
                print("failed", err, flush=True)
                if fails >= 20:
                    print("too many failures (usage limit?); stopping", flush=True)
                    ex.shutdown(cancel_futures=True)
                    break
            if k % 50 == 0:
                print(k, "/", len(todo), flush=True)
    print("finished pass; failures:", fails, flush=True)


def main():
    ap0 = argparse.ArgumentParser(add_help=False)
    ap0.add_argument("--cli", type=int, default=0)
    a0, _ = ap0.parse_known_args()
    if a0.cli:
        run_cli(list(items()), a0.cli)
        return
    import anthropic
    ap = argparse.ArgumentParser()
    ap.add_argument("--cli", type=int, default=0)
    ap.add_argument("--pilot", type=int, default=0)
    ap.add_argument("--submit", action="store_true")
    ap.add_argument("--collect", action="store_true")
    args = ap.parse_args()
    client = anthropic.Anthropic()
    all_items = list(items())
    if args.pilot:
        cost = 0.0
        for i, prompt, listed in all_items[:args.pilot]:
            msg = client.messages.create(**params(prompt))
            r = record(i, listed, msg)
            cost += (r["input_tokens"] * 4 + r["output_tokens"] * 20) / 1e6
            print(prompt.split("Question:")[1])
            print(json.dumps({k: r[k] for k in ("benchmark_correct", "answers", "missing", "input_tokens", "output_tokens")}, indent=1))
        print(f"pilot cost ${cost:.3f}; full run at batch price about ${cost / args.pilot * len(all_items) / 2:.1f}")
    if args.submit:
        from anthropic.types.message_create_params import MessageCreateParamsNonStreaming
        from anthropic.types.messages.batch_create_params import Request
        reqs = [Request(custom_id=i, params=MessageCreateParamsNonStreaming(**params(p))) for i, p, _ in all_items]
        batch = client.messages.batches.create(requests=reqs)
        BATCH_FILE.write_text(batch.id)
        print("submitted", batch.id, len(reqs))
    if args.collect:
        bid = BATCH_FILE.read_text().strip()
        while client.messages.batches.retrieve(bid).processing_status != "ended":
            time.sleep(60)
        listed = {i: l for i, _, l in all_items}
        n_ok = n_bad = 0
        with open(OUT, "w") as f:
            for res in client.messages.batches.results(bid):
                if res.result.type == "succeeded" and res.result.message.stop_reason == "end_turn":
                    f.write(json.dumps(record(res.custom_id, listed[res.custom_id], res.result.message)) + "\n")
                    n_ok += 1
                else:
                    print("not succeeded:", res.custom_id, res.result.type,
                          getattr(getattr(res.result, "message", None), "stop_reason", None))
                    n_bad += 1
        print(f"written {n_ok}, failed {n_bad}")


if __name__ == "__main__":
    main()
