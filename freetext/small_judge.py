"""Small judge: decides for every pair of distinct (normalized) answers to a question
whether they mean the same thing. Runs a local model through ollama.

Writes one JSON line per pair to data/raw/freetext/small_judge_<model>.jsonl and resumes
from that file. Usage: python freetext/small_judge.py [--model qwen3.5:9b]
"""
import argparse, itertools, json, time, urllib.request
from common import RAW, load_answers, load_instances, normalize

PROMPT = ("Question: {q}\nAnswer 1: {a}\nAnswer 2: {b}\n"
          "Do the two answers give the same answer to the question? Reply with yes or no only.")


def ask(model, prompt):
    body = {"model": model, "prompt": prompt, "stream": False, "think": False,
            "options": {"temperature": 0, "num_predict": 3, "seed": 0}}
    req = urllib.request.Request("http://localhost:11434/api/generate", json.dumps(body).encode(),
                                 {"Content-Type": "application/json"})
    return json.load(urllib.request.urlopen(req, timeout=300))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="qwen3.5:9b")
    args = ap.parse_args()
    out = RAW.parent / f"small_judge_{args.model.replace(':', '_')}.jsonl"
    done = set()
    if out.exists():
        for line in open(out):
            r = json.loads(line)
            done.add((r["id"], r["a"], r["b"]))
    models, ids, A, _ = load_answers()
    inst = load_instances()
    todo = []
    for i in ids:
        u = sorted({normalize(x) for x in A[i].values() if normalize(x)})
        # one raw representative per normalized answer (first model in sorted order)
        rep = {}
        for m in models:
            n = normalize(A[i][m])
            if n and n not in rep:
                rep[n] = A[i][m]
        for a, b in itertools.combinations(u, 2):
            if (i, a, b) not in done:
                todo.append((i, a, b, rep[a], rep[b]))
    print(f"{len(done)} pairs done, {len(todo)} to go", flush=True)
    t0 = time.time()
    with open(out, "a") as f:
        for k, (i, a, b, ra, rb) in enumerate(todo):
            r = ask(args.model, PROMPT.format(q=inst[i][1], a=ra, b=rb))
            resp = r["response"].strip().lower()
            f.write(json.dumps({"id": i, "a": a, "b": b, "raw_a": ra, "raw_b": rb,
                                "same": resp.startswith("yes"), "response": resp,
                                "prompt_tokens": r.get("prompt_eval_count"),
                                "output_tokens": r.get("eval_count")}) + "\n")
            if k % 500 == 0:
                f.flush()
                print(f"{k}/{len(todo)} {time.time() - t0:.0f}s", flush=True)
    print("finished", flush=True)


if __name__ == "__main__":
    main()
