"""Shared helpers for the free-text task (HELM Lite, Natural Questions, open book)."""
import json, re, string
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RAW = ROOT / "data" / "raw" / "freetext" / "helm_nq_openbook"
BENCHMARK = "openai_gpt-4o-2024-08-06"


def normalize(s):
    """SQuAD-style normalization: lower case, no punctuation, no articles, single spaces."""
    s = s.lower()
    s = "".join(ch for ch in s if ch not in set(string.punctuation))
    s = re.sub(r"\b(a|an|the)\b", " ", s)
    return " ".join(s.split())


def load_answers():
    """Return (models, ids, answers[id][model] = raw text, stats[id][model])."""
    models, answers, stats = [], {}, {}
    # one file per model, named by its HELM name with ":" written as "__" (a ":" is not allowed in
    # file names on Windows), e.g. amazon_nova-micro-v1__0.json for amazon_nova-micro-v1:0
    files = {f.stem.replace("__", ":"): f for f in (RAW / "preds").glob("*.json")}
    for m, f in sorted(files.items()):
        models.append(m)
        for x in json.load(open(f)):
            answers.setdefault(x["instance_id"], {})[m] = x["predicted_text"].strip()
            stats.setdefault(x["instance_id"], {})[m] = x["stats"]
    ids = sorted(answers)
    return models, ids, answers, stats


def load_instances():
    """Return {id: (passage, question, [gold answers])}."""
    out = {}
    for x in json.load(open(RAW / "instances.json")):
        text = x["input"]["text"]
        passage, _, question = text.rpartition("Question:")
        passage = passage.replace("Passage:", "", 1).strip()
        gold = [r["output"]["text"] for r in x["references"] if "correct" in r["tags"]]
        out[x["id"]] = (passage, question.strip(), gold)
    return out
