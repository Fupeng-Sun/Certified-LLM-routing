"""Rebuild the three files in data/raw/ from the releases they come from.

    mmlupro_3k_generator_training.csv.gz   3,000 MMLU-Pro questions x 19 models
    headlines_18models_long.csv.gz         10,000 gold-price headlines x 18 models
    agnews_18models_long.csv.gz            7,600 AG News items x 18 models

Sources (see README.md, "Rebuilding data/raw from the sources"):

  --bench-release    LLMRouterBench data release, bench-release.tar.gz from
                     https://huggingface.co/datasets/NPULH/LLMRouterBench (the archive itself or the
                     folder it extracts to). Answers and costs of the thirteen large models on
                     MMLU-Pro (data set mmlupro, split test_3000), the question texts, answer keys and
                     subjects (the category that each prompt names).
  --frugalgpt        folder with AGNEWS_{train,test}.csv and HEADLINES_{train,test}.csv of FrugalGPT
                     release 0.0.1 (https://github.com/stanford-futuredata/FrugalGPT/releases/tag/0.0.1):
                     the models of 2023.
  --dataholder       folder with AGNEWS.sqlite and HEADLINES.sqlite of
                     https://github.com/lchen001/DataHolder/releases/tag/v0.0.3: the models of 2024.
  data/source/mmlupro_small_models.csv.gz
                     answers and token counts of the six small models on the same 3,000 questions,
                     from our own runs (in this repository).

usage:
  python data/build_raw.py --bench-release SRC/bench-release.tar.gz \
      --frugalgpt SRC/frugalgpt --dataholder SRC/dataholder [--out DIR] [--check] [--only DS ...]

The files are written to --out (default data/rebuilt/); data/raw/ is written only if it is given
explicitly as --out. --check compares every column of every row of the rebuilt files with data/raw/
as text and prints the differences. Needs only pandas.

The files in data/raw/ were assembled in several steps in 2026, some of which stored numbers in
text form; the rebuild repeats those steps where they changed a value (see _pandas_pre22_float and
_spreadsheet_text), so that the output equals data/raw/ value for value.
"""
from __future__ import annotations

import argparse
import ast
import gzip
import io
import json
import pickle
import re
import sqlite3
import sys
import tarfile
from decimal import ROUND_HALF_UP, Decimal
from pathlib import Path

import pandas as pd

HERE = Path(__file__).resolve().parent
RAW_DIR = HERE / "raw"
SMALL_MODELS_CSV = HERE / "source" / "mmlupro_small_models.csv.gz"

FILES = {
    "mmlupro": "mmlupro_3k_generator_training.csv.gz",
    "headlines": "headlines_18models_long.csv.gz",
    "agnews": "agnews_18models_long.csv.gz",
}

# Benchmark model of each data set (the trusted, expensive model; set in build/stages/00_setup.py).
BENCHMARK = {
    "mmlupro": "gpt-5",
    "headlines": "openaichat/gpt-4-turbo",
    "agnews": "togetherai/meta-llama/Meta-Llama-3.1-405B-Instruct-Turbo",
}

# =================================================================================================
# MMLU-Pro
# =================================================================================================
MMLUPRO_COLUMNS = ["item_id", "query_number", "subject", "ground_truth_option", "question_text",
                   "model_id", "model_name", "family", "provider", "predicted_option", "is_correct",
                   "is_invalid", "total_cost_usd"]

# Fingerprint of the 3,000 questions of split test_3000 in the LLMRouterBench release.
MMLUPRO_FINGERPRINT = "048b39e0ed481da8d6d04e4e009b815783f336802393fc7f1f5f9b2e1571e825"

# The nineteen models in the order of the rows of each question: (model, family, provider).
# The thirteen models not in SMALL_MODEL_PRICES come from LLMRouterBench (its folder mmlupro/test_3000
# also holds intern-s1-new and openrouter, which are not used).
MMLUPRO_MODELS = [
    ("gpt-5", "OpenAI", "OpenAI"),
    ("claude-sonnet-4", "Anthropic", "Anthropic"),
    ("deepseek-r1-0528", "DeepSeek", "DeepSeek"),
    ("deepseek-v3-0324", "DeepSeek", "DeepSeek"),
    ("deepseek-v3.1-terminus", "DeepSeek", "DeepSeek"),
    ("gemini-2.5-flash", "Google", "Google"),
    ("gemini-2.5-pro", "Google", "Google"),
    ("gemma-3-4b-it", "Gemma (Google)", "Google"),
    ("glm-4.6", "Zhipu", "Zhipu"),
    ("gpt-5-chat", "OpenAI", "OpenAI"),
    ("intern-s1", "InternLM", "InternLM"),
    ("kimi-k2-0905", "Moonshot/Kimi", "Moonshot"),
    ("llama-3.2-3b-instruct", "Llama (Meta)", "Meta"),
    ("ministral-3-8b-instruct", "Mistral", "Mistral"),
    ("phi-4-mini-instruct", "Phi (Microsoft)", "Microsoft"),
    ("qwen3-235b-a22b-2507", "Qwen (Alibaba)", "Alibaba"),
    ("qwen3-235b-a22b-thinking-2507", "Qwen (Alibaba)", "Alibaba"),
    ("qwen3-4b", "Qwen (Alibaba)", "Alibaba"),
    ("qwen3-8b", "Qwen (Alibaba)", "Alibaba"),
]

# Per-token API prices used for the costs of the six small models (US dollars per million input
# and output tokens; prices of hosted API providers, March 2026; Qwen3-4B at the OpenRouter rate of December 2026).
# build/stages/00_setup.py has a different price table (PRICES_MMLUPRO); it only orders the models
# for sequential execution and does not enter the costs in data/raw/.
SMALL_MODEL_PRICES = {
    "llama-3.2-3b-instruct": (0.06, 0.06),
    "phi-4-mini-instruct": (0.075, 0.30),
    "qwen3-4b": (0.0715, 0.273),
    "gemma-3-4b-it": (0.04, 0.08),
    "ministral-3-8b-instruct": (0.15, 0.15),
    "qwen3-8b": (0.05, 0.40),
}
LARGE_MODELS = [m for m, _, _ in MMLUPRO_MODELS if m not in SMALL_MODEL_PRICES]
OPTION_LETTERS = set("ABCDEFGHIJ")


def _pandas_pre22_float(text: str) -> float:
    """Number that pandas < 2.2 reads from a CSV field (C parser, default settings).

    That parser keeps at most 17 significant digits, counting the leading zeros of numbers below
    one, and scales by a power of ten in one floating-point operation. Its result can differ from
    the nearest double in the last bits (for example '0.00035999999999999997' becomes
    0.0003599999999999). Some files behind data/raw/ were read and written again with it.
    """
    s = text.strip()
    negative = s.startswith("-")
    m = re.fullmatch(r"(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?", s.lstrip("+-"))
    if m is None:
        raise ValueError(f"not a number: {text!r}")
    number, n_digits, exponent = 0.0, 0, 0
    for ch in m.group(1):
        if n_digits < 17:
            number = number * 10.0 + int(ch)
            n_digits += 1
        else:
            exponent += 1
    for ch in m.group(2) or "":
        if n_digits >= 17:
            break
        number = number * 10.0 + int(ch)
        n_digits += 1
        exponent -= 1
    if negative:
        number = -number
    if m.group(3):
        exponent += int(m.group(3))
    if exponent > 0:
        return number * float(f"1e{exponent}")
    if exponent < -308:
        return number / float(f"1e{-308 - exponent}") / 1e308
    return number / float(f"1e{-exponent}")


def _spreadsheet_text(value: float) -> str:
    """Text a spreadsheet program wrote for a cost when the MMLU-Pro table (one row per question)
    was saved from it in March 2026.

    Costs that the previous CSV file gave in scientific notation (Python writes numbers below
    1e-4 that way) were stored with three significant digits (format 0.00E+00); the others with at
    most eleven characters, that is nine decimals. Rounding is half up on the decimal digits of
    the previous file.
    """
    if value == 0:
        return "0"
    text = repr(float(value))
    d = Decimal(text)
    if "e" in text:
        q = d.quantize(Decimal(10) ** (d.adjusted() - 2), rounding=ROUND_HALF_UP)
        mantissa, exp = format(q, ".2E").split("E")
        return f"{mantissa}E{int(exp):+03d}"
    out = format(d.quantize(Decimal("1e-9"), rounding=ROUND_HALF_UP), "f")
    return out.rstrip("0").rstrip(".") if "." in out else out


def _option_letter(prediction) -> str:
    """Option letter A-J of a recorded answer, else INVALID. Answers written in LaTeX such as
    '\\text{B}' or '\\text{Answer: } \\$E' are reduced to the letter."""
    s = "" if prediction is None else str(prediction)
    for token in ("\\text{", "Answer:", "\\$", "$", "}"):
        s = s.replace(token, "")
    s = "".join(s.split())
    return s if s in OPTION_LETTERS else "INVALID"


def _bench_release_files(path: Path) -> dict:
    """{model: parsed JSON} for the large models, from bench-release.tar.gz or the extracted folder
    (bench-release/..., results/bench/... or the folder of the data sets itself)."""
    pattern = re.compile(r"(?:^|/)mmlupro/test_3000/([^/]+)/[^/]+\.json$")
    found = {}
    if path.is_file():
        with tarfile.open(path, "r:*") as tar:
            for member in tar:
                m = pattern.search(member.name)
                if member.isfile() and m and m.group(1) in LARGE_MODELS:
                    if m.group(1) in found:
                        raise SystemExit(f"two result files for {m.group(1)} in {path}")
                    found[m.group(1)] = json.load(tar.extractfile(member))
                    if len(found) == len(LARGE_MODELS):
                        break
    else:
        for sub in ["", "bench-release", "bench", "results/bench"]:
            base = path / sub / "mmlupro" / "test_3000"
            if base.is_dir():
                break
        else:
            raise SystemExit(f"no mmlupro/test_3000 folder under {path}")
        for model in LARGE_MODELS:
            files = sorted((base / model).glob("*.json"))
            if len(files) != 1:
                raise SystemExit(f"expected one result file in {base / model}, found {len(files)}")
            found[model] = json.loads(files[0].read_text(encoding="utf-8"))
    missing = [m for m in LARGE_MODELS if m not in found]
    if missing:
        raise SystemExit(f"no MMLU-Pro results for {missing} in {path}")
    return found


def _mmlupro_subjects(prompts: pd.Series) -> pd.Series:
    """Subject of each question: the MMLU-Pro category that its prompt names ("Answer the following
    chemistry question. ..."), capitalized as in the data ("Computer science")."""
    category = prompts.str.extract(r"^Answer the following (.+?) question\.", expand=False)
    if category.isna().any():
        raise SystemExit(f"no category in the prompts of questions {list(category[category.isna()].index[:5])}")
    return category.str.strip().map(lambda c: c[:1].upper() + c[1:])


def build_mmlupro(bench_release: Path, small_models: Path = SMALL_MODELS_CSV) -> pd.DataFrame:
    runs = _bench_release_files(bench_release)
    answers, costs = {}, {}
    questions = keys = None
    for model in LARGE_MODELS:
        run = runs[model]
        if run.get("data_fingerprint") != MMLUPRO_FINGERPRINT:
            raise SystemExit(f"{model}: unexpected data fingerprint {run.get('data_fingerprint')}")
        rec = pd.DataFrame(run["records"]).set_index("index").sort_index()
        if list(rec.index) != list(range(1, 3001)):
            raise SystemExit(f"{model}: questions are not numbered 1..3000")
        if questions is None:
            questions, keys, prompts = rec["origin_query"], rec["ground_truth"], rec["prompt"]
        elif not (rec["origin_query"].equals(questions) and rec["ground_truth"].equals(keys)):
            raise SystemExit(f"{model}: questions or answer keys differ from those of {LARGE_MODELS[0]}")
        answers[model] = rec["prediction"].map(_option_letter)
        costs[model] = rec["cost"].astype(float).map(_spreadsheet_text)

    small = pd.read_csv(small_models).set_index("query_number").sort_index()
    if list(small.index) != list(range(1, 3001)):
        raise SystemExit(f"{small_models}: questions are not numbered 1..3000")
    for model, (p_in, p_out) in SMALL_MODEL_PRICES.items():
        answers[model] = small[f"{model}_answer"].map(
            lambda a: a.strip() if isinstance(a, str) and a.strip() in OPTION_LETTERS else "INVALID")
        # Cost as computed in March 2026: tokens times price per million tokens; the result was
        # written to CSV and read back with pandas < 2.2 before the table was saved as text.
        dollars = (small[f"{model}_input_tokens"].fillna(0).astype(float) * p_in / 1_000_000
                   + small[f"{model}_output_tokens"].fillna(0).astype(float) * p_out / 1_000_000)
        costs[model] = dollars.map(lambda v: _spreadsheet_text(_pandas_pre22_float(repr(float(v)))))

    subjects = _mmlupro_subjects(prompts)
    rows = []
    for q in questions.index:
        for model, family, provider in MMLUPRO_MODELS:
            pred = answers[model][q]
            rows.append((f"mmlu_{q:06d}", q, subjects[q], keys[q], questions[q], model, model,
                         family, provider, pred, int(pred == keys[q]), int(pred == "INVALID"),
                         float(costs[model][q])))
    return pd.DataFrame(rows, columns=MMLUPRO_COLUMNS)


# =================================================================================================
# Gold-price headlines and AG News
# =================================================================================================
NEWS_COLUMNS = ["item_id", "query_number", "subject", "split", "ground_truth_option",
                "question_text", "model_id", "model_name", "family", "provider", "pool_year",
                "predicted_option", "raw_answer", "is_correct", "is_invalid", "prompt_tokens",
                "completion_tokens", "total_cost_usd"]

# Name in the releases, labels (in the order of the option letters A-D) and subject column.
NEWS = {
    "headlines": dict(release="HEADLINES", labels=["up", "down", "neutral", "none"],
                      subject="Gold-price headlines"),
    "agnews": dict(release="AGNEWS", labels=["World", "Sports", "Business", "Sci/Tech"],
                   subject="News"),
}

# The eighteen models kept for both data sets: model_id -> (family, provider, pool_year).
# Models of 2023 from the FrugalGPT release, models of 2024 from the DataHolder release; the other
# models of the two releases (GPT-4, GPT-3.5-Turbo, GPT-4o of May 2024, Cohere, GPT-J, ...) are not
# used. The benchmark models are in BENCHMARK.
NEWS_MODELS = {
    "ai21/j1-grande": ("J1", "AI21", 2023),
    "ai21/j1-large": ("J1", "AI21", 2023),
    "textsynth/fairseq_gpt_13B": ("TextSynth", "TextSynth", 2023),
    "ai21/jamba-1.5-large": ("Jamba", "AI21", 2024),
    "ai21/jamba-1.5-mini": ("Jamba", "AI21", 2024),
    "anthropic/claude-3-5-sonnet-20240620": ("Anthropic", "Anthropic", 2024),
    "anthropic/claude-3-haiku-20240307": ("Anthropic", "Anthropic", 2024),
    "google/gemini-1.5-flash": ("Gemini", "Google", 2024),
    "google/gemini-1.5-flash-8b": ("Gemini", "Google", 2024),
    "google/gemini-1.5-pro": ("Gemini", "Google", 2024),
    "openaichat/gpt-4-turbo": ("OpenAI", "OpenAI", 2024),
    "openaichat/gpt-4o-2024-08-06": ("OpenAI", "OpenAI", 2024),
    "openaichat/gpt-4o-mini": ("OpenAI", "OpenAI", 2024),
    "togetherai/Qwen/Qwen2-72B-Instruct": ("Alibaba", "Alibaba", 2024),
    "togetherai/google/gemma-2-9b-it": ("Gemma", "Google", 2024),
    "togetherai/meta-llama/Meta-Llama-3-70B-Instruct-Turbo": ("Meta", "Meta", 2024),
    "togetherai/meta-llama/Meta-Llama-3.1-405B-Instruct-Turbo": ("Meta", "Meta", 2024),
    "togetherai/mistralai/Mistral-7B-Instruct-v0.1": ("Mistral", "Mistral", 2024),
}


def _last_question(prompt: str) -> str:
    """The query of a few-shot prompt: the text after the last 'Q: ' and before the final 'A:'."""
    i = prompt.rfind("\nQ: ")
    return prompt[i + 4:].rsplit("\nA:", 1)[0].strip()


def _news_2023(spec: dict, frugalgpt: Path) -> pd.DataFrame:
    """Models of 2023: one row per (query, model) of <NAME>_{train,test}.csv; train is the
    'history' split, test the 'test' split. Costs are those recorded in the release."""
    name = spec["release"]
    letters = dict(zip(spec["labels"], "ABCD"))
    parts = []
    for file, split in ((f"{name}_train.csv", "history"), (f"{name}_test.csv", "test")):
        part = pd.read_csv(frugalgpt / file, dtype={"cost": str})
        parts.append(part.assign(split=split))
    df = pd.concat(parts, ignore_index=True)
    df["cost"] = df["cost"].map(_pandas_pre22_float)
    df["answer"] = df["answer"].astype(str).str.strip()
    df["ref_answer"] = df["ref_answer"].astype(str).str.strip()
    df["question_text"] = df["query"].map(_last_question)
    number = {q: k + 1 for k, q in enumerate(df["query"].drop_duplicates())}
    df["query_number"] = df["query"].map(number)
    df["item_id"] = df["query_number"].map(lambda k: f"{name.lower()[:3]}_{k:06d}")
    df["ground_truth_option"] = df["ref_answer"].map(letters)
    df["predicted_option"] = df["answer"].map(letters).fillna("INVALID")
    df["model_id"] = df["model name"]
    df["model_name"] = df["model name"]
    df["raw_answer"] = df["answer"]
    df["total_cost_usd"] = df["cost"]
    df["prompt_tokens"] = float("nan")  # the release records no token counts
    df["completion_tokens"] = float("nan")
    return df


class _Record:
    """Placeholder for the classes of the API client libraries pickled in the DataHolder caches."""

    def __init__(self, *args, **kwargs):
        self.__dict__.update(kwargs)

    def __setstate__(self, state):
        self.__dict__.update(state if isinstance(state, dict) else {})


class _SafeUnpickler(pickle.Unpickler):
    """Reads the cached API responses without importing any module: every class is replaced by
    _Record. Only plain dictionaries (OpenAI and Together AI responses) keep their token counts."""

    def find_class(self, module, name):
        return _Record


def _news_2024(spec: dict, dataholder: Path, questions: pd.DataFrame) -> pd.DataFrame:
    """Models of 2024 from the response cache <NAME>.sqlite (key: the request, value: the pickled
    response with fields completion, cost and raw). The query is matched to the 2023 items by its
    text. A completion is read as a label after dropping a leading 'A:' or 'Answer:' and quotes,
    stars and periods around it (case ignored); anything else is INVALID."""
    labels = spec["labels"]
    letters = dict(zip(labels, "ABCD"))
    lower = {lab.lower(): lab for lab in labels}
    wanted = {m for m, (_, _, year) in NEWS_MODELS.items() if year == 2024}
    con = sqlite3.connect(f"file:{dataholder / (spec['release'] + '.sqlite')}?mode=ro", uri=True)
    rows = []
    for key, value in con.execute("SELECT key, value FROM unnamed ORDER BY rowid"):
        request = ast.literal_eval(key)
        service = request["service_id"]
        if service not in wanted:
            continue
        resp = _SafeUnpickler(io.BytesIO(value)).load()
        raw = resp.get("raw", {}) if isinstance(resp, dict) else {}
        usage = (raw.get("usage") or raw.get("usageMetadata") or {}) if isinstance(raw, dict) else {}
        rows.append(dict(
            model_id=service, question_text=_last_question(request["query"]),
            raw_answer=str(resp.get("completion", "")).strip(),
            total_cost_usd=float(resp.get("cost", 0)),
            prompt_tokens=usage.get("prompt_tokens") or usage.get("input_tokens") or usage.get("promptTokenCount"),
            completion_tokens=(usage.get("completion_tokens") or usage.get("output_tokens")
                               or usage.get("candidatesTokenCount"))))
    con.close()
    df = pd.DataFrame(rows)
    df = df[df["question_text"].isin(questions.index)].drop_duplicates(["model_id", "question_text"])
    coverage = df.groupby("model_id")["question_text"].nunique()
    short = coverage[coverage < len(questions)]
    if len(short) or set(coverage.index) != wanted:
        raise SystemExit(f"{spec['release']}.sqlite: incomplete responses for "
                         f"{sorted(set(short.index) | (wanted - set(coverage.index)))}")
    df = df.join(questions, on="question_text")

    def label(completion):
        s = str(completion).strip().split("\n")[0].strip()
        s = re.sub(r"^(A:|Answer:)\s*", "", s, flags=re.I).strip(" .\"'*")
        return lower.get(s.lower())

    df["predicted_option"] = df["raw_answer"].map(label).map(letters).fillna("INVALID")
    df["model_name"] = df["model_id"].str.split("/").str[-1]
    return df


def build_news(ds: str, frugalgpt: Path, dataholder: Path) -> pd.DataFrame:
    spec = NEWS[ds]
    old = _news_2023(spec, frugalgpt)
    questions = (old.drop_duplicates("item_id").set_index("question_text")
                 [["item_id", "query_number", "split", "ground_truth_option"]])
    old = old[old["model_id"].isin(NEWS_MODELS)]
    if old["model_id"].nunique() != sum(y == 2023 for _, _, y in NEWS_MODELS.values()):
        raise SystemExit(f"{spec['release']}: models of 2023 missing in the FrugalGPT files")
    new = _news_2024(spec, dataholder, questions)
    df = pd.concat([old, new], ignore_index=True)
    df["subject"] = spec["subject"]
    df["family"] = df["model_id"].map(lambda m: NEWS_MODELS[m][0])
    df["provider"] = df["model_id"].map(lambda m: NEWS_MODELS[m][1])
    df["pool_year"] = df["model_id"].map(lambda m: NEWS_MODELS[m][2])
    df["is_invalid"] = (df["predicted_option"] == "INVALID").astype(int)
    df["is_correct"] = (df["predicted_option"] == df["ground_truth_option"]).astype(int)
    df = df.sort_values(["query_number", "pool_year", "model_id"])[NEWS_COLUMNS]
    # The table was written to CSV and read back once with pandas < 2.2 before it was saved in
    # data/raw/: fields such as 'nan' or 'None' became empty and costs were read as in
    # _pandas_pre22_float. Repeat that round trip.
    buf = io.StringIO()
    df.to_csv(buf, index=False, lineterminator="\n")
    buf.seek(0)
    df = pd.read_csv(buf, dtype=str)
    df["total_cost_usd"] = df["total_cost_usd"].map(_pandas_pre22_float)
    return df.reset_index(drop=True)


# =================================================================================================
# Output and comparison
# =================================================================================================
def write_csv_gz(df: pd.DataFrame, path: Path) -> None:
    """Gzipped CSV with a fixed header (no file name, time 0), so that equal tables give equal files."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "wb") as fh, gzip.GzipFile(filename="", mode="wb", fileobj=fh, mtime=0) as gz:
        with io.TextIOWrapper(gz, encoding="utf-8", newline="") as text:
            df.to_csv(text, index=False, lineterminator="\n")


def compare(new_path: Path, ref_path: Path, show: int = 5) -> bool:
    """Compare two CSV files as text, column by column; print the differences."""
    new = pd.read_csv(new_path, dtype=str, keep_default_na=False)
    ref = pd.read_csv(ref_path, dtype=str, keep_default_na=False)
    print(f"  {new_path.name}: rebuilt {new.shape[0]:,} x {new.shape[1]}, data/raw {ref.shape[0]:,} x {ref.shape[1]}")
    ok = True
    if list(new.columns) != list(ref.columns):
        print(f"    columns differ: rebuilt {list(new.columns)}\n                    data/raw {list(ref.columns)}")
        ok = False
    if len(new) != len(ref):
        print("    numbers of rows differ")
        return False
    for col in [c for c in ref.columns if c in new.columns]:
        diff = new[col].values != ref[col].values
        if diff.any():
            ok = False
            print(f"    {col}: {int(diff.sum()):,} rows differ")
            ex = pd.DataFrame({"rebuilt": new[col][diff], "data/raw": ref[col][diff]}).head(show)
            for i, r in ex.iterrows():
                print(f"      row {i + 2}: rebuilt {r['rebuilt'][:80]!r}  data/raw {r['data/raw'][:80]!r}")
    print("    identical in every column and row" if ok else "    DIFFERENT")
    return ok


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--bench-release", type=Path, help="bench-release.tar.gz of LLMRouterBench, or its extracted folder")
    ap.add_argument("--frugalgpt", type=Path, help="folder with {AGNEWS,HEADLINES}_{train,test}.csv of FrugalGPT 0.0.1")
    ap.add_argument("--dataholder", type=Path, help="folder with AGNEWS.sqlite and HEADLINES.sqlite of DataHolder v0.0.3")
    ap.add_argument("--small-models", type=Path, default=SMALL_MODELS_CSV, help="answers and tokens of the six small models")
    ap.add_argument("--out", type=Path, default=HERE / "rebuilt", help="output folder (default data/rebuilt/)")
    ap.add_argument("--only", nargs="+", choices=list(FILES), default=list(FILES), help="data sets to rebuild")
    ap.add_argument("--check", action="store_true", help="compare the rebuilt files with data/raw/")
    args = ap.parse_args(argv)

    need = {"mmlupro": ["bench_release"], "headlines": ["frugalgpt", "dataholder"],
            "agnews": ["frugalgpt", "dataholder"]}
    missing = sorted({f"--{a.replace('_', '-')}" for ds in args.only for a in need[ds] if getattr(args, a) is None})
    if missing:
        ap.error("missing source(s): " + ", ".join(missing))

    ok = True
    for ds in args.only:
        print(f"{ds}: building", flush=True)
        if ds == "mmlupro":
            df = build_mmlupro(args.bench_release, args.small_models)
        else:
            df = build_news(ds, args.frugalgpt, args.dataholder)
        bench = df[df["model_id"] == BENCHMARK[ds]]
        print(f"  {df['item_id'].nunique():,} queries x {df['model_id'].nunique()} models; benchmark "
              f"{BENCHMARK[ds]}: accuracy {bench['is_correct'].astype(int).mean():.4f}, "
              f"cost {bench['total_cost_usd'].astype(float).sum():.2f} USD")
        path = args.out / FILES[ds]
        write_csv_gz(df, path)
        print(f"  written {path}")
        if args.check:
            ok &= compare(path, RAW_DIR / FILES[ds])
    if args.check:
        print("all files identical to data/raw/" if ok else "differences found")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
