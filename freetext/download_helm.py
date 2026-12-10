"""Download the HELM Lite runs of Natural Questions (open book) that the free-text task uses.

The answers of the models come from the public HELM Lite release (Stanford CRFM, Apache 2.0) on
Google Cloud Storage. `data/raw/freetext/helm_nq_openbook/runs.txt` lists one line per model:
the HELM Lite release and the name of the run. For every run, the script downloads
`display_predictions.json` to `preds/<model>.json` (a ":" in the HELM model name is written as
"__", since Windows does not allow it in file names); from the run of the benchmark model GPT-4o
it also downloads `instances.json` (the 1,000 passages, questions and reference answers, the same
in every run) and `run_spec.json` (the prompt), saved as `run_spec_gpt4o.json`.

usage (from the repository root):
    python freetext/download_helm.py            # (re)writes data/raw/freetext/helm_nq_openbook/
    python freetext/download_helm.py --check    # downloads to a temporary folder and compares
                                                # every file with the one in data/raw/ byte by byte
"""
import shutil
import sys
import tempfile
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import BENCHMARK, RAW

URL = "https://storage.googleapis.com/crfm-helm-public/lite/benchmark_output/runs/{version}/{run}/{file}"


def runs():
    out = []
    for line in (RAW / "runs.txt").read_text().splitlines():
        if line.strip():
            version, run = line.split()
            out.append((version, run, run.split("model=")[1]))
    return out


def download(dest: Path) -> list:
    (dest / "preds").mkdir(parents=True, exist_ok=True)
    written = []
    for version, run, model in runs():
        files = [("display_predictions.json", Path("preds") / f"{model.replace(':', '__')}.json")]
        if model == BENCHMARK:
            files += [("instances.json", Path("instances.json")), ("run_spec.json", Path("run_spec_gpt4o.json"))]
        for name, target in files:
            with urllib.request.urlopen(URL.format(version=version, run=run, file=name), timeout=120) as r:
                (dest / target).write_bytes(r.read())
            written.append(target)
            print(f"  {version} {model}: {name} -> {target}", flush=True)
    return written


def main(argv):
    if "--check" not in argv:
        download(RAW)
        return
    with tempfile.TemporaryDirectory() as tmp:
        written = download(Path(tmp))
        bad = [t for t in written if not (RAW / t).exists() or (RAW / t).read_bytes() != (Path(tmp) / t).read_bytes()]
        extra = sorted(set(p.relative_to(RAW) for p in (RAW / "preds").glob("*.json")) - set(written))
    print(f"{len(written) - len(bad)} of {len(written)} files identical to data/raw/freetext/helm_nq_openbook/"
          + (f"; different or missing: {[str(t) for t in bad]}" if bad else "")
          + (f"; not in runs.txt: {[str(t) for t in extra]}" if extra else ""))
    sys.exit(1 if bad or extra else 0)


if __name__ == "__main__":
    main(sys.argv[1:])
