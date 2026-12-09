"""Build data/raw/further/: which models answer which questions correctly, on the further data sets
on which paper Section 3.2 examines the independence assumption (notebook Section 13).

Each data set <k> gives two files: <k>.csv.gz with one row per (question, model) and the columns
    item_id, model_name, is_correct
where is_correct is 1 for a correct answer and 0 otherwise (an invalid or missing answer counts as
wrong, as everywhere in the paper), and <k>_questions.csv.gz with the columns item_id, question_text
(the text from which notebook Section 13 computes the sentence embedding of each question).

Data sets and sources (all public; see README.md, "Further data sets"):

  LLMRouterBench (--bench-release, the release that data/build_raw.py also reads):
    arcc, medqa, winogrande, bbh, math500   the same twenty small models (7-9B parameters)
    simpleqa                                fifteen large models, short free-text answers graded
                                            against a reference answer by a model
    livecodebench                           thirty-eight models, programs graded by test cases
  MathArena (--matharena, a folder with the output data sets of the competitions below):
    matharena2025   AIME 2025, HMMT February 2025, HMMT November 2025, BRUMO 2025, SMT 2025,
                    CMIMC 2025
    matharena2026   AIME 2026, HMMT February 2026
    Only the first of the four runs of each model is used. A model is kept if it answered at
    least 90% of the problems of the group, and a problem is kept if every kept model answered it.
  SPROUT (--sprout, the data set CARROT-LLM-Routing/SPROUT): thirteen models of 2024, answers
    graded by a model; one file per source data set:
    sprout_mmlupro, sprout_math, sprout_openhermes, sprout_gpqa, sprout_musr (three parts),
    sprout_ragbench (twelve parts). Questions with a missing grade and repeated prompts are dropped.

A model that answers no question of a data set correctly is dropped (on SimpleQA, the run of
intern-s1-new scored every answer as wrong).

usage:
  python data/build_further.py --download SRC/further            # MathArena and SPROUT, pinned revisions
  python data/build_further.py --bench-release SRC/bench-release.tar.gz \
      --matharena SRC/further/matharena --sprout SRC/further/sprout [--out DIR] [--check] [--only ...]

The files are written to --out (default data/rebuilt/further/); --check compares them with
data/raw/further/. Needs pandas and pyarrow.
"""
from __future__ import annotations

import argparse
import gzip
import io
import json
import re
import sys
import tarfile
import urllib.request
from pathlib import Path

import pandas as pd

HERE = Path(__file__).resolve().parent
RAW_DIR = HERE / "raw" / "further"

BENCH_SETS = {
    "arcc": "arcc/test",
    "medqa": "medqa/test",
    "winogrande": "winogrande/valid",
    "bbh": "bbh/test",
    "math500": "math500/test",
    "simpleqa": "simpleqa/test",
    "livecodebench": "livecodebench/test",
}

# Hugging Face data sets and the revisions used for the paper (December 2026).
MATHARENA = {
    "aime_2025": "16e93d3bb9b0a25ea9422893464d46b3c5ff0ae9",
    "hmmt_feb_2025": "e3fb6c74f24eabf83413eb9e62b9816c1f3f7d2e",
    "hmmt_nov_2025": "1cdfff8872c0b035bba1bc1b1f2d4cd4e29d09ff",
    "brumo_2025": "3b234efea64d03f80ec57a85e29879fc41b04864",
    "smt_2025": "bf5c9e10a65c9cdd53c609628ad0aac0edc0eedf",
    "cmimc_2025": "27826187da75fb124dca803cc0274d3c5694df5c",
    "aime_2026": "f916cfc3eebc6ffbbf57d70918e79804d740806f",
    "hmmt_feb_2026": "4523bd2724d5da98d36b89b1609b839cbc03ef00",
}
MATHARENA_GROUPS = {
    "matharena2025": ["aime_2025", "hmmt_feb_2025", "hmmt_nov_2025", "brumo_2025", "smt_2025", "cmimc_2025"],
    "matharena2026": ["aime_2026", "hmmt_feb_2026"],
}
MATHARENA_MIN_COVERAGE = 0.9
SPROUT_REPO = ("CARROT-LLM-Routing/SPROUT", "d54e3cda2189ca1ed13a877a44ed34736c4b6920")
SPROUT_GROUPS = {
    "sprout_mmlupro": ["TIGER-Lab/MMLU-Pro"],
    "sprout_math": ["lighteval/MATH/all", "lighteval/MATH/all/test"],
    "sprout_openhermes": ["openhermes/teknium"],
    "sprout_gpqa": ["Idavidrein/gpqa/gpqa_extended"],
    "sprout_musr": ["TAUR-Lab/MuSR", "TAUR-Lab/MuSR/object_placements", "TAUR-Lab/MuSR/team_allocation"],
    "sprout_ragbench": ["rungalileo/ragbench/"],          # prefix: the twelve RAGBench parts
}
SPROUT_META = {"key", "dataset", "dataset_level", "dataset_idx", "prompt", "golden_answer"}

ALL_SETS = list(BENCH_SETS) + list(MATHARENA_GROUPS) + list(SPROUT_GROUPS)
COLUMNS = ["item_id", "model_name", "is_correct"]


# =================================================================================================
# Download (MathArena and SPROUT at the pinned revisions)
# =================================================================================================
def _hf_files(repo: str, rev: str) -> list:
    url = f"https://huggingface.co/api/datasets/{repo}/tree/{rev}/data"
    with urllib.request.urlopen(url) as r:
        return [f["path"] for f in json.load(r) if f["path"].endswith(".parquet")]


def _hf_get(repo: str, rev: str, path: str, dest: Path) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists():
        return
    url = f"https://huggingface.co/datasets/{repo}/resolve/{rev}/{path}"
    print(f"  {repo}/{path}", flush=True)
    tmp = dest.with_suffix(".part")
    urllib.request.urlretrieve(url, tmp)
    tmp.rename(dest)


def download(folder: Path) -> None:
    for comp, rev in MATHARENA.items():
        repo = f"MathArena/{comp}_outputs"
        for p in _hf_files(repo, rev):
            _hf_get(repo, rev, p, folder / "matharena" / comp / p)
    repo, rev = SPROUT_REPO
    for p in _hf_files(repo, rev):
        _hf_get(repo, rev, p, folder / "sprout" / p)


# =================================================================================================
# LLMRouterBench
# =================================================================================================
def _bench_records(path: Path, wanted: dict) -> dict:
    """{data set: {model: records}} for the splits in `wanted` ({data set: 'name/split'}), from
    bench-release.tar.gz (one pass) or the extracted folder."""
    pats = {ds: re.compile(rf"(?:^|/){re.escape(split)}/([^/]+)/[^/]+\.json$") for ds, split in wanted.items()}
    found = {ds: {} for ds in wanted}

    def add(ds, model, obj, where):
        if model in found[ds]:
            raise SystemExit(f"two result files for {model} in {wanted[ds]} ({where})")
        found[ds][model] = obj["records"]

    if path.is_file():
        with tarfile.open(path, "r:*") as tar:
            for member in tar:
                if not member.isfile():
                    continue
                for ds, pat in pats.items():
                    m = pat.search(member.name)
                    if m:
                        add(ds, m.group(1), json.load(tar.extractfile(member)), member.name)
    else:
        for ds, split in wanted.items():
            for sub in ["", "bench-release", "bench", "results/bench"]:
                base = path / sub / split
                if base.is_dir():
                    break
            else:
                raise SystemExit(f"no {split} folder under {path}")
            for mdir in sorted(p for p in base.iterdir() if p.is_dir()):
                for f in sorted(mdir.glob("*.json")):
                    add(ds, mdir.name, json.loads(f.read_text(encoding="utf-8")), f)
    for ds in wanted:
        if not found[ds]:
            raise SystemExit(f"no results for {wanted[ds]} in {path}")
    return found


def _score(v) -> int:
    try:
        return int(float(v) >= 0.5)
    except (TypeError, ValueError):
        return 0


def build_bench(ds: str, records: dict) -> pd.DataFrame:
    rows, text = [], {}
    for model, recs in records.items():
        for r in recs:
            i = str(r["index"])
            text.setdefault(i, r.get("origin_query") or r.get("prompt") or "")
            rows.append((i, model, _score(r.get("score"))))
    d = pd.DataFrame(rows, columns=["item_id", "model_name", "is_correct"])
    n_models = d.model_name.nunique()
    full = d.groupby("item_id").model_name.nunique()
    d = d[d.item_id.isin(full[full == n_models].index)]       # questions answered by every model
    d["question_text"] = d.item_id.map(text)
    return d


# =================================================================================================
# MathArena
# =================================================================================================
def build_matharena(comps: list, folder: Path) -> pd.DataFrame:
    frames = []
    for comp in comps:
        files = sorted((folder / comp).rglob("*.parquet"))
        if not files:
            raise SystemExit(f"no parquet files for {comp} under {folder}")
        for f in files:
            d = pd.read_parquet(f, columns=["problem_idx", "problem", "model_name", "idx_answer", "correct"])
            d = d[d.idx_answer == 0]
            d["item_id"] = comp + ":" + d.problem_idx.astype(str)
            frames.append(d)
    d = pd.concat(frames, ignore_index=True).drop_duplicates(["item_id", "model_name"])
    n_items = d.item_id.nunique()
    cover = d.groupby("model_name").item_id.nunique()
    keep = cover[cover >= MATHARENA_MIN_COVERAGE * n_items].index
    d = d[d.model_name.isin(keep)]
    full = d.groupby("item_id").model_name.nunique()
    d = d[d.item_id.isin(full[full == len(keep)].index)]
    return pd.DataFrame({"item_id": d.item_id, "question_text": d.problem, "model_name": d.model_name,
                         "is_correct": d.correct.astype(bool).astype(int)})


# =================================================================================================
# SPROUT
# =================================================================================================
def _sprout_table(folder: Path) -> pd.DataFrame:
    files = sorted(folder.rglob("*.parquet"))
    if not files:
        raise SystemExit(f"no parquet files under {folder}")
    import pyarrow.parquet as pq
    models = [n for n in pq.read_schema(files[0]).names if n not in SPROUT_META]
    frames = []
    for f in files:
        d = pd.read_parquet(f, columns=["key", "dataset", "prompt"] + models)
        for m in models:
            d[m] = d[m].map(lambda v: None if v is None else v.get("score"))
        frames.append(d)
    d = pd.concat(frames, ignore_index=True)
    return d, models


def build_sprout(sources: list, table: pd.DataFrame, models: list) -> pd.DataFrame:
    sel = table.dataset.isin(sources) | table.dataset.str.startswith(tuple(s for s in sources if s.endswith("/")))
    d = table[sel].dropna(subset=models).drop_duplicates("prompt").sort_values("key")
    long = d.melt(id_vars=["key", "prompt"], value_vars=models, var_name="model_name", value_name="score")
    return pd.DataFrame({"item_id": long.key, "question_text": long.prompt, "model_name": long.model_name,
                         "is_correct": (long.score.astype(float) >= 0.5).astype(int)})


# =================================================================================================
# Output
# =================================================================================================
def finish(d: pd.DataFrame) -> pd.DataFrame:
    acc = d.groupby("model_name").is_correct.mean()
    d = d[d.model_name.isin(acc[acc > 0].index)]
    order = {k: i for i, k in enumerate(sorted(d.item_id.unique(), key=lambda s: (len(s), s)))}
    d = d.assign(_o=d.item_id.map(order)).sort_values(["_o", "model_name"]).drop(columns="_o")
    q = d.drop_duplicates("item_id")[["item_id", "question_text"]].reset_index(drop=True)
    return d[COLUMNS].reset_index(drop=True), q


def write_csv_gz(df: pd.DataFrame, path: Path) -> None:
    """Gzipped CSV with a fixed header (no file name, time 0), so that equal tables give equal files."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "wb") as fh, gzip.GzipFile(filename="", mode="wb", fileobj=fh, mtime=0) as gz:
        with io.TextIOWrapper(gz, encoding="utf-8", newline="") as text:
            df.to_csv(text, index=False, lineterminator="\n")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--download", type=Path, help="download MathArena and SPROUT into this folder and stop")
    ap.add_argument("--bench-release", type=Path, help="bench-release.tar.gz of LLMRouterBench, or its extracted folder")
    ap.add_argument("--matharena", type=Path, help="folder with one subfolder per MathArena competition")
    ap.add_argument("--sprout", type=Path, help="folder with the parquet files of SPROUT")
    ap.add_argument("--out", type=Path, default=HERE / "rebuilt" / "further", help="output folder")
    ap.add_argument("--only", nargs="+", choices=ALL_SETS, default=ALL_SETS)
    ap.add_argument("--check", action="store_true", help="compare the rebuilt files with data/raw/further/")
    args = ap.parse_args(argv)
    if args.download:
        download(args.download)
        return 0

    need = {**{k: "bench_release" for k in BENCH_SETS}, **{k: "matharena" for k in MATHARENA_GROUPS},
            **{k: "sprout" for k in SPROUT_GROUPS}}
    missing = sorted({f"--{need[k].replace('_', '-')}" for k in args.only if getattr(args, need[k]) is None})
    if missing:
        ap.error("missing source(s): " + ", ".join(missing))

    bench = {k: BENCH_SETS[k] for k in args.only if k in BENCH_SETS}
    records = _bench_records(args.bench_release, bench) if bench else {}
    sprout = _sprout_table(args.sprout) if any(k in SPROUT_GROUPS for k in args.only) else None
    ok = True
    for k in args.only:
        if k in BENCH_SETS:
            d = build_bench(k, records[k])
        elif k in MATHARENA_GROUPS:
            d = build_matharena(MATHARENA_GROUPS[k], args.matharena)
        else:
            d = build_sprout(SPROUT_GROUPS[k], *sprout)
        d, q = finish(d)
        path = args.out / f"{k}.csv.gz"
        write_csv_gz(d, path)
        write_csv_gz(q, args.out / f"{k}_questions.csv.gz")
        acc = d.groupby("model_name").is_correct.mean()
        print(f"{k}: {d.item_id.nunique():,} questions x {d.model_name.nunique()} models, accuracy "
              f"{acc.min():.3f}-{acc.max():.3f}; written {path}", flush=True)
        if args.check:
            same = True
            for name in (path.name, f"{k}_questions.csv.gz"):
                ref = RAW_DIR / name
                same &= ref.exists() and pd.read_csv(ref, dtype=str, keep_default_na=False).equals(
                    pd.read_csv(args.out / name, dtype=str, keep_default_na=False))
            print("  identical to data/raw/further/" if same else "  DIFFERENT from data/raw/further/")
            ok &= same
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
