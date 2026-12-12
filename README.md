# Cost-optimal LLM ensembles: code and data

Code that reproduces the figures, tables and numbers of the numerical parts of

> F. Sun, Z. Liu, W. Wiesemann. *Strength in Numbers? Cost-Optimal LLM Ensembles under Correlated
> Errors.*

The experiments are organized in `LLM_ensemble_paper.ipynb` in the order of the paper. The folder `lean/` contains a Lean 4 formalization of the proofs of the paper (no `sorry`; its
`README.md` describes the build and the axiom audit, and `Coverage.md` maps every result to its
Lean statement). The NQ vote and cost helpers are in `freetext/judging.py`.

| Notebook section | Paper | Main outputs |
|---|---|---|
| 1. Setup | | paths, per-data-set settings (`DATASETS`), stage switches (`RUN`) |
| 2. The independence assumption on MMLU-Pro | Sections 3.2-3.3: `fig:dependence19`, `fig:pareto-indep`; Appendix A.1: `tab:models`, `tab:frontiers` | `results/mmlupro/fallacy/`, `tables/models_mmlupro.tex`, `tables/frontiers_mmlupro.tex` |
| 3. The generator | Section 6.1, Appendix D.1.2: `tab:estimation` | `data/synthetic/*.csv`, `results/<ds>/generator/` |
| 4. Validation of the generator | Appendix D.1.2: `fig:fidelity`, `tab:fidelity-summary` (further validation below, "The generator: details not in the paper") | `results/<ds>/validation/` |
| 5. The certified lookahead algorithm | full tables below: `tables/alpha_structure_<ds>.tex`; Section 5.5: the constants of the bounds | `results/<ds>/lookahead/` (constants in `theory_constants.json`), `tables/alpha_structure_<ds>.tex` |
| 6. ThriftLLM and the hindsight envelope | Section 6.4: the envelope in `fig:comparison`; Appendix D.2 | `results/<ds>/thriftllm/` |
| 7. CaMVo and the comparison on one order | Appendix D.2: `fig:camvo-knob`, `fig:embedding` | `results/<ds>/camvo/` |
| 8. Summary tables | Section 6.4: `tab:counts`; full tables below: `tables/matched_cost_all.tex`; comparison supplement: `tab:camvo-grid` | `tables/*.tex` |
| 9. Export to the paper | | copies the figures and tables into the Overleaf project |
| 10. Robustness: random orders, fixed explore-then-commit, simple baselines | Section 6.3: `fig:alpha-structure`, `fig:robustness`; Appendix D.3: `tab:simple`, `fig:m1` | `results/<ds>/robustness/`, `figures/robustness/`, `figures/mmlupro/robustness/`, `tables/robustness_*.tex` |
| 11. Longer streams | not in the paper (a stream of 500,000 MMLU-Pro queries) | `results/mmlupro/long_stream/`, `tables/long_stream_mmlupro.tex` |
| 12. Further numbers quoted in the paper | Sections 3, 6.3 and 6.4, Appendix D: numbers derived from the saved results | `results/paper_numbers.json` |
| 13. The independence assumption on further data sets | Section 3.2: `tab:further`; Appendix A.2: `tab:further-app` | `results/further/independence_further.csv`, `tables/further_main.tex`, `tables/further_appendix.tex` |
| 14. Regret as a function of the length of the stream | Section 6.3: `fig:scaling` | `results/<ds>/scaling/`, `figures/scaling/scaling.png` |
| 15. Regret decomposition: exploration, certification, selection | Section 6.3: `fig:regret` | `results/<ds>/selection/`, `figures/selection/regret.png` |
| 16. ThriftLLM and CaMVo on the 200 random orders | Section 6.4: `fig:comparison`, `fig:comparison-accuracy` (and, through Section 8, `tab:counts`, `tab:matched-all`) | `results/<ds>/baselines_orders/`, `figures/baselines_orders/` |
| 17. The optimizer's curse under independence on the four tasks | Section 3.4: `tab:curse`; Section 3.3: the ensemble selected for a target equal to the accuracy of the benchmark model, and the two effects of the dependence (wrong answers of the bare majorities, unanimous and correct teams) on the four tasks; Appendix A: the same analysis for the agreement with the benchmark model (`tab:agreement`) | `results/curse/curse.json`, `results/curse/curse_agreement.json`, `results/curse/curse_effects.json`, `tables/curse.tex`, `tables/agreement.tex` |

`<ds>` is one of the four tasks `mmlupro` (MMLU-Pro), `headlines` (gold-price headlines), `agnews`
(AG News) and `nqopen` (Natural Questions, free-text answers). Figures go to `figures/<ds>/<stage>/`
at 200 dpi. Sections 13-16 were added after the first release and come after the earlier sections
in the notebook, although the paper quotes them in Sections 3 and 6.

**Terms.** The code keeps the names it had when it was written: an ensemble of the paper (a team of
auxiliary models with a threshold) is a *pipeline* in the code (`pipeline_id`, `*_pipelines_*`),
an answer is a *label*, and the cost of a run is `total_procedure_cost` or `total_cost`. The
certified lookahead algorithm of the paper is the variant `certified_empirical_m1=1000` in
`results/<ds>/robustness/runs.csv`, `results/<ds>/scaling/runs_*.csv` and
`results/<ds>/selection/decomposition_robustness.csv`.

## Running it

```bash
python3.9 -m venv .venv && source .venv/bin/activate
pip install -r requirements.txt
jupyter lab LLM_ensemble_paper.ipynb
```

The switches in `RUN` (Section 1) decide, stage by stage, whether results are recomputed or read
back from `results/`. With all switches off, the notebook redraws every figure and rewrites every
table from `results/` in about a minute. The stages depend on each other in the order of the
notebook: the generator writes the synthetic streams, and Sections 4-7 read them; Section 7 also
reads the results of Sections 5 and 6. Sections 10, 11, 14 and 15 use the definitions of Sections 3
and 5, Sections 11 and 15 also those of Section 10, and Section 16 those of Sections 6, 7 and 10.
Sections 8 and 12 read the saved results of Sections 13-16 (`results/<ds>/baselines_orders/` and
the others), and Section 9 copies figures and tables only if they exist; if you recompute
Sections 13-16, run Sections 8, 9 and 12 again after them.

Wall times on a MacBook (18 cores, 12 numba threads), measured with the three classification
tasks for Sections 2-11 and with all four tasks for Sections 13-16:

| Stage | Time |
|---|---|
| 2. Independence fallacy (1,245,184 pipelines on 3,000 questions) | 2 min |
| 3. Generator (EM fit, 50k streams, sensitivity checks) | 6 min |
| 4. Validation (every pipeline on real and synthetic data) | 1.5 min |
| 5. Certified lookahead (30 targets) | 1 min |
| 6. ThriftLLM (240 runs) and the hindsight envelope | 4 min |
| 7. CaMVo (24 runs) | 8 min |
| 10. Random orders (200 orders of each stream, 30 targets, 7 variants) | 2 h |
| 11. Longer streams (a stream of 500,000 MMLU-Pro queries, 20 orders) | 25 min |
| 13. Further data sets (18 data sets; sentence embeddings on the first run) | 2 min |
| 14. Length of the stream (6 lengths from 25,000 to 1,000,000 queries, 4 tasks, 20 orders) | 6 h |
| 15. Regret decomposition (the 200 orders of Section 10, 30 targets) | 45 min |
| 16. ThriftLLM and CaMVo on the 200 orders of each stream | 14 h (resumable, one file per order) |
| 17. Optimizer's curse (every ensemble of the four tasks, real queries; accuracy and agreement) | 2 min |

**Files not in git.** The synthetic streams (`data/synthetic/`, 0.8 GB) and seven large
per-pipeline result files (listed in `.gitignore`) are regenerated by the notebook. After a fresh
clone, run the notebook once with the switches of Sections 2-7 in `RUN` set to `True` (about 25
minutes). Section 11 writes a further stream of 500,000 queries (1 GB) to `data/synthetic/` the first
time it runs, and Section 14 writes streams of up to 1,000,000 queries (about 14 GB in all).

## Data

`data/raw/` holds the real responses, one row per (query, model), gzipped:

| File | Queries | Models | Benchmark model |
|---|---|---|---|
| `mmlupro_3k_generator_training.csv.gz` | 3,000 MMLU-Pro questions (in December 2026 the answer keys of questions 1650, 2279 and 2488 were restored and the subjects of 220 questions corrected) | 19 | GPT-5 |
| `headlines_18models_long.csv.gz` | 10,000 gold-price headlines | 18 | GPT-4-Turbo |
| `agnews_18models_long.csv.gz` | 7,600 AG News items | 18 | Llama-3.1-405B |
| `freetext/nqopen_16models_long.csv.gz` | 1,000 Natural Questions questions (open book, free-text answers) | 16 | GPT-4o |

Columns include the query text, the model's answer (`predicted_option`, `INVALID` when no answer
could be read), correctness, invalid flag and the realized cost in US dollars
(`total_cost_usd`). On Natural Questions, `predicted_option` is a letter that codes which answers
are used by the generator (see "The free-text task" below); real votes use `raw_answer` and the recorded pairwise judgments. Model costs exclude judges.

### Sources of the responses

- **MMLU-Pro, thirteen large models** (GPT-5 and the twelve other large models of `tab:models`):
  answers, correctness and costs from the data release of LLMRouterBench (H. Li et al., *LLMRouterBench:
  A Massive Benchmark and Unified Framework for LLM Routing*, Findings of ACL 2026, arXiv:2601.07206;
  code <https://github.com/ynulihao/LLMRouterBench>, data `bench-release.tar.gz` at
  <https://huggingface.co/datasets/NPULH/LLMRouterBench>; MIT license), data set `mmlupro`, split
  `test_3000`. Answers written in LaTeX (for example `\boxed{\text{B}}`) were reduced to the option
  letter, and correctness was recomputed from that letter, so a few accuracies are slightly higher
  than the scores in the release.
- **MMLU-Pro, six small models** (Llama-3.2-3B-Instruct, Phi-4-mini-instruct, Qwen3-4B, Gemma-3-4B-it,
  Ministral-3-8B-Instruct, Qwen3-8B): answered the same questions in our own runs; their costs are the
  token counts priced at the per-token rates of hosted API providers (Qwen3-4B at the OpenRouter rate
  of December 2026, $0.0715 / $0.273 per million input / output tokens).
- **Headlines and AG News**: the models of 2023 (J1-Large, J1-Grande, fairseq GPT-13B) from release
  0.0.1 of FrugalGPT (L. Chen, M. Zaharia, J. Zou, *FrugalGPT: How to Use Large Language Models While
  Reducing Cost and Improving Performance*, TMLR 2024; <https://github.com/stanford-futuredata/FrugalGPT>,
  Apache License 2.0), the models of 2024 from release v0.0.3 of
  <https://github.com/lchen001/DataHolder> (Apache License 2.0). We converted them to one row per
  (query, model) and kept eighteen models.

The files in `data/raw/` are derived from these releases, whose licenses apply to them. Please cite
the releases together with our paper when you use the data.

### Rebuilding `data/raw/` from the sources

`data/build_raw.py` rebuilds the three files in `data/raw/` from the public releases and from
`data/source/mmlupro_small_models.csv.gz`, and checks the result against `data/raw/`. Download
(about 3.6 GB in total):

| Source | Files | Used for |
|---|---|---|
| LLMRouterBench, <https://huggingface.co/datasets/NPULH/LLMRouterBench> | `bench-release.tar.gz` (1.3 GB; no need to extract it) | MMLU-Pro: questions, subjects, answer keys, and the answers and costs of the thirteen large models |
| FrugalGPT release 0.0.1, <https://github.com/stanford-futuredata/FrugalGPT/releases/tag/0.0.1> | `HEADLINES_train.csv`, `HEADLINES_test.csv`, `AGNEWS_train.csv`, `AGNEWS_test.csv` (0.3 GB) | Headlines and AG News: queries, labels, models of 2023 |
| DataHolder release v0.0.3, <https://github.com/lchen001/DataHolder/releases/tag/v0.0.3> | `HEADLINES.sqlite`, `AGNEWS.sqlite` (2.0 GB) | Headlines and AG News: models of 2024 |

```bash
SRC=/path/to/sources; mkdir -p $SRC/frugalgpt $SRC/dataholder
curl -L -o $SRC/bench-release.tar.gz https://huggingface.co/datasets/NPULH/LLMRouterBench/resolve/main/bench-release.tar.gz
for f in HEADLINES_train HEADLINES_test AGNEWS_train AGNEWS_test; do
  curl -L -o $SRC/frugalgpt/$f.csv https://github.com/stanford-futuredata/FrugalGPT/releases/download/0.0.1/$f.csv; done
for f in HEADLINES AGNEWS; do
  curl -L -o $SRC/dataholder/$f.sqlite https://github.com/lchen001/DataHolder/releases/download/v0.0.3/$f.sqlite; done
python data/build_raw.py --bench-release $SRC/bench-release.tar.gz \
    --frugalgpt $SRC/frugalgpt --dataholder $SRC/dataholder --check
```

The files are written to `data/rebuilt/` (choose another folder with `--out`; the script overwrites
`data/raw/` only if you pass `--out data/raw`). `--only mmlupro headlines agnews` selects data sets.
With `--check`, the script compares every column of every row with `data/raw/` and prints
"identical in every column and row" for each file. A run takes about a minute.

For MMLU-Pro, the script

- takes the thirteen large models from `mmlupro/test_3000` of the LLMRouterBench release, reduces
  answers written in LaTeX to the option letter and recomputes correctness from it;
- takes the subject of a question from the MMLU-Pro category that its prompt names;
- takes the six small models from `data/source/`, with costs equal to the token counts times the
  per-token prices in `SMALL_MODEL_PRICES`;
- rounds costs as they were stored when the table was assembled: below $0.0001 to three
  significant digits, otherwise to nine decimals. No cost changes by more than $5·10⁻⁸.

For headlines and AG News, the queries, labels and models of 2023 come from FrugalGPT. The train
files form the `history` split and the test files the `test` split, and the query text is the last
question of the few-shot prompt. The models of 2024 come from the cached API responses in the
DataHolder files. Answers are mapped to the labels A-D, the eighteen models are those in
`NEWS_MODELS`, and costs are as recorded in the releases.

**What cannot be rebuilt.** The answers and token counts of the six small models on MMLU-Pro
(Llama-3.2-3B-Instruct, Phi-4-mini-instruct, Qwen3-4B, Gemma-3-4B-it, Ministral-3-8B-Instruct,
Qwen3-8B) come from our own local runs. The inference software and its settings were not recorded. `data/source/mmlupro_small_models.csv.gz` is therefore
the primary record of these runs, and the script starts from it.

### The free-text task: Natural Questions (paper Appendix D.1.1, `app:freetext`)

`data/raw/freetext/` holds everything from which `nqopen_16models_long.csv.gz` is built, and
`freetext/` the scripts:

| File | Content | Made by |
|---|---|---|
| `helm_nq_openbook/preds/<model>.json`, `instances.json`, `run_spec_gpt4o.json`, `runs.txt` | the answers, token counts and prompts of nineteen models on the 1,000 questions of the open-book version of Natural Questions, from the public HELM Lite release (P. Liang et al., *Holistic Evaluation of Language Models*, TMLR 2023; runs of releases v1.6.0-v1.13.0, listed in `runs.txt`) | `freetext/download_helm.py` |
| `small_judge_qwen3.5_9b.jsonl` | for every pair of distinct answers to a question, whether the small judge (Qwen3.5-9B, run locally through ollama, temperature 0) finds that they mean the same | `freetext/small_judge.py` |
| `agreement_judge_claude-haiku-5-5_cli.jsonl` | the judge of the agreement: for every question and distinct candidate answer, whether Claude Haiku 5.5 finds that it gives the same answer as GPT-4o; the judge sees the passage, the question and the answers, not the reference answers | `freetext/agreement_judge.py --cli 8` (Claude Code CLI) |
| `frontier_judge_claude-opus-5-5_cli.jsonl` | the reference judge: for every question and distinct answer, whether Claude Opus 5.5 finds it correct (given the reference answers) and whether it means the same as the answer of GPT-4o; used only to report accuracy and to check the other judges | `freetext/frontier_judge.py --cli` (Claude Code CLI) |
| `frontier_judge_claude-haiku-5-5_cli.jsonl` | an earlier run of Claude Haiku 5.5 with the prompt of `frontier_judge.py` (with reference answers); kept for the record, not used | `freetext/frontier_judge.py --cli` |
| `nqopen_16models_long.csv.gz` | the sixteen models used in the paper (three of the nineteen, `DROP` in `build_labels.py`, are not used), with the answers coded by letters and the cost of every call | `freetext/build_labels.py` |

Real Natural Questions votes use `freetext/judging.py`. Each ensemble groups only its members,
in the same fixed list-price order as sequential execution. An answer joins the earliest group
whose first answer the small judge accepts. The ensemble returns that first answer when its group
reaches the threshold, and falls back when no group can reach it. Haiku judges the returned answer's
agreement with GPT-4o; Opus judges its correctness for evaluation. Neither decision is inferred
from a global partition. Normalized-identical answers compare for free; each visited comparison
of unequal, nonempty answers costs `$0.0000281`. Empty answers abstain.

The generator requires transitive letters. `build_labels.py` therefore gives the benchmark answer
and every answer that the judge of the agreement finds to give the same answer the benchmark's
letter, groups the remaining valid answers with the small judge in fixed list-price order, and
permutes the letters per question. The correct letter is the benchmark's if Opus finds the
benchmark answer correct, otherwise the letter with the most Opus-correct answers. The letters
reproduce the agreement of every single model with GPT-4o exactly; an answer that is correct but
gives a different answer than the correct letter counts as wrong (82.6% of the labels are correct
against 86.3% of the answers by Opus). Synthetic letters use equality as a transitive judge in the
vote and of the agreement. Generator fidelity (Section 4 of the notebook) compares the synthetic
queries with the real letters; `python freetext/coding_effect.py` measures how far the letters differ
from the votes with the recorded judges (`results/nqopen/validation/coding_effect.json`).

The long CSV stores bare model costs. On NQ, the certified algorithm, ThriftLLM, CaMVo and simple
procedures add the paid comparisons actually visited while grouping their called answers, stopping
when their own execution stops. ThriftLLM groups in its confidence order and CaMVo in its selected
member order; their original weighted votes are retained. ThriftLLM charges comparison costs to
its remaining budget once each answer arrives, so the last paid comparisons can exceed the
remaining budget and prevent further model calls. Its selection budget uses estimated model costs.
CaMVo's subset search likewise minimizes model costs, and its reported cost includes its vote's
judges. Its self-supervised updates need no agreement judge.

Full observation pays all models, every unordered pair of candidate models with unequal valid
answers, and one Haiku call per explored question at `$0.00031` (about 780 input and 470 output tokens). Repeated pairs of
distinct text across different candidate-model pairs are charged separately; normalized-identical
pairs are free. Haiku's price is per batched query, rather than a per-candidate price. Opus is used
only to prepare/evaluate data, and no procedure observes its correctness decisions.
`freetext/evaluate.py` evaluates the paper's sixteen-model pool with these real votes.

Other tasks and their conventions are unchanged. Rebuild the notebook after editing stages with
`python build/build_notebook.py`. An offline smoke/regression check is
`python -m freetext.test_judging`; it does not call a model or run long experiments.

To check or rebuild the files (from the repository root):

```bash
python freetext/download_helm.py --check   # downloads the 21 HELM files and compares them byte by byte
python freetext/build_labels.py            # deterministic generator coding and bare model costs
```

The judges are model calls and cannot be repeated exactly; their outputs in `data/raw/freetext/`
are therefore the primary record. `small_judge.py` needs ollama with the model `qwen3.5:9b`;
`frontier_judge.py` needs Python 3.10 or later with the `anthropic` package (Message Batches API)
or the Claude Code CLI, and a credential. Both resume from their output files. Natural Questions
(T. Kwiatkowski et al., TACL 2019) is released under CC BY-SA 3.0, which applies to the questions,
passages and reference answers in these files; the HELM code is released under the Apache License
2.0. Please cite both together with our paper when you use the data.

### The generator: details not in the paper (notebook Sections 3-4; paper Appendix D.1.2, `app:gen`)

The paper (Appendix D.1.2) states the model, the fit and the validation in brief. The details below
complete it; the code is in Sections 3 (model and fit) and 4 (validation) of the notebook.

**Families.** On MMLU-Pro, the families with more than one member are DeepSeek (three models),
Gemini (two), OpenAI (two), the two large Qwen models and five of the six small models (all but
Phi-4-mini), which come from four providers and are grouped by size. On the news tasks, the families
are the model lines of the providers (Anthropic, Gemini, J1, Jamba, Meta, OpenAI); on Natural
Questions, Gemini and Nova (three models each), Meta, OpenAI and Qwen (two each). A model whose
family has no other member has no family effect. On MMLU-Pro and Natural Questions the possible
answers of every synthetic query (ten and twenty-six) are permuted at the end.

**Class-specific abilities.** On a headline of the class *none*, for example, the ability
`A[k,l]` is close to -11 for Mistral-7B and close to +5 for GPT-4-Turbo.

**Invalid state.** Models with fewer than five invalid responses in the data have an invalid
probability of zero, which leaves eleven, ten and twelve models with an invalid state on MMLU-Pro
and the two news tasks and one model, Gemma-2-9B, on Natural Questions.

**Cost pools.** A synthetic response draws its cost from the costs of the same model on the real
queries of the same difficulty bin with the same outcome (correct, valid wrong, invalid). If this
pool has fewer than five entries, it is replaced by the costs of the model with that outcome over
all bins and, if the pool of the invalid outcome is still too small, by the costs of its wrong
answers.

**EM algorithm.** The likelihood of a query averages the model over the 81 grid points of the
difficulty, over a 13-point Gauss-Hermite grid for the effect of each family (the families are
conditionally independent given the difficulty) and over the |Y|-1 candidate distractors. The
M-step re-estimates `(A, B)` and `tau_F` by weighted logistic fits, `omega_k` as the
posterior-weighted frequency with which the wrong answer of model k falls on the distractor, and
`U_l` as the posterior frequency of each wrong answer among the queries of class l. Twenty-five
iterations are run; the log-likelihood is flat after about fifteen on every task (MMLU-Pro: from
-49,696 to -45,219). Each `A[k,l]` is then adjusted by root finding so that the expected accuracy
of model k on class l equals its observed accuracy. `tau_inv` is chosen on the grid
{0, 0.5, ..., 3} to minimize the total variation distance between the real and the simulated
distribution of the number of invalid responses per query. The generator has 165, 493, 503 and 136
free parameters on the four tasks.

**Difficulty of a real query.** The posterior mean is shrunk toward the center: on MMLU-Pro, the
3.5% and 3.3% of the questions that every model solves or misses lie at the two ends of the range
from -2.1 to 3.9, and on the headlines and on Natural Questions the 50% and 46% that are solved by
all models lie at the easy end. Real queries are cut into five rank bins of equal size and the
50,000 synthetic queries into five bins of 10,000. On the headlines and on Natural Questions, the
accuracy of every model decreases from the first to the fifth bin; on MMLU-Pro and AG News it does
so for all but three and six models, whose accuracy rises from one of the first three bins to the
next (on MMLU-Pro it falls from 100% to 42% for GPT-5 and from 100% to 17% for Qwen3-4B).

**Shape of the difficulty distribution.** On MMLU-Pro and Natural Questions, a fixed Student-t
distribution with three to ten degrees of freedom or a normal distribution fits about as well as
the learned one. On the news tasks, the learned distributions place more mass on the easy side and
differ across the classes.

**Further validation (figures in `figures/<ds>/validation/`).**
* Pareto frontiers of the real and the synthetic data (former `tab:frontier`): `results/<ds>/validation/frontier_ratio_inv.csv`
  (cost ratio synthetic / real by accuracy level) and `figures/<ds>/validation/frontier_overlay_inv.png`.
* `ncorrect_histogram_inv.png`: share of queries on which a given number of models are correct,
  real and synthetic (former `fig:gen-dependence`, top).
* `pair_agreement_gap_inv.png`: for every pair of models, the gap (synthetic minus real) in the
  rate at which the two give the same valid answer; only a few cells lie beyond 2.5 pp (former
  `fig:gen-dependence`, bottom).
* `hist_accuracy_gap_inv.png`, `heat_mean_acc_gap_by_d_inv.png`,
  `heat_mean_fallback_gap_by_d_inv.png`: distribution of the accuracy gap over all ensembles and,
  by team size and number of votes beyond a bare majority, the mean accuracy and fallback gaps
  (former `fig:gen-gaps`). The polarization of the real responses shows in the fallback gaps; the
  accuracy gaps are small in every class.

### Full tables (formerly paper Appendix D.5)

* Every certified run on each stream (target, agreement and its margin,
  accuracy, total cost, explored queries, fallback rate, team size and threshold; former
  `tab:alpha-structure`): `tables/alpha_structure_<ds>.tex`.
* The comparison at matched cost with ThriftLLM and CaMVo for every target on the four streams
  (former `tab:matched-all`): `tables/matched_cost_all.tex`.
* All ThriftLLM and CaMVo runs: `results/<ds>/baselines_orders/`.

### Further data sets (notebook Section 13)

`data/raw/further/` holds, for each further data set on which Section 3.2 of the paper examines the
independence assumption, which models answer which questions correctly (`<k>.csv.gz`: `item_id`,
`model_name`, `is_correct`) and the question texts (`<k>_questions.csv.gz`). No model was called for
them; they are derived from three public releases by `data/build_further.py`:

| Files | Source | Models | License |
|---|---|---|---|
| `arcc`, `medqa`, `winogrande`, `bbh`, `math500` | LLMRouterBench release (above): splits `arcc/test`, `medqa/test`, `winogrande/valid`, `bbh/test`, `math500/test` | the same twenty small models (7-9B) | MIT |
| `simpleqa`, `livecodebench` (Appendix A.2) | LLMRouterBench release: `simpleqa/test`, `livecodebench/test` | 14 and 38 | MIT |
| `matharena2025`, `matharena2026` | MathArena (M. Balunović et al., *MathArena: Evaluating LLMs on Uncontaminated Math Competitions*, arXiv:2505.23281), data sets `MathArena/<competition>_outputs` on Hugging Face at the revisions pinned in the script: AIME, HMMT (February and November), BRUMO, SMT and CMIMC 2025; AIME and HMMT February 2026 | 21 and 31 | CC BY-NC-SA 4.0, which therefore applies to these two files |
| `sprout_*` (Appendix A.2; **not in git**) | SPROUT (S. Somerstep et al., *CARROT: A Cost Aware Rate Optimal Router*, arXiv:2502.03261), `CARROT-LLM-Routing/SPROUT` on Hugging Face | 13 models of 2024 | none stated, so the files are not redistributed |

On MathArena, the first of the four runs of every model is used; a model is kept if it answered at
least 90% of the problems of the group, and a problem if every kept model answered it. A model that
answers no question of a data set correctly is dropped (on SimpleQA, the run of `intern-s1-new`).
To rebuild the files (and to create the SPROUT files, which Section 13 otherwise reads from its saved
results), install `pyarrow` and run

```bash
python data/build_further.py --download $SRC/further           # MathArena and SPROUT, 1.5 GB
python data/build_further.py --bench-release $SRC/bench-release.tar.gz \
    --matharena $SRC/further/matharena --sprout $SRC/further/sprout --check
```

`data/cache/` holds the all-MiniLM-L6-v2 sentence embeddings of the real query texts, which CaMVo
uses as its context. They are recomputed (with `sentence-transformers`, which downloads the model)
only if a file is missing.

## Reproducibility

Every random step has a fixed seed, so a run from the raw data reproduces `results/` and the tables
exactly (identical numbers, not just rounded ones; only the recorded run times differ), including
the eight synthetic streams of 50,000 queries byte for byte. The figures are drawn from these results; run inside
Jupyter rather than as a script, they can differ by a pixel or two in size. We checked this by
running the notebook from a fresh clone on macOS (Apple silicon) with the package versions of
`requirements.txt`. On other platforms, floating-point rounding can change a few synthetic draws (on
Linux, one of the 950,000 synthetic MMLU-Pro answers and 0.4% of the synthetic costs), so that the
numbers downstream can differ slightly.

The four tasks are treated identically:

- one generator (Section 3) writes all four streams; the NQ real-data vote uses recorded pairwise judges, and its synthetic letters use an equality judge;
- an invalid response is a vote for no answer everywhere (`invalid_can_form_consensus = False`);
- CaMVo's text donors are drawn from the real queries.

The certified algorithm, ThriftLLM and CaMVo see the same randomly ordered stream of each task
(`shuffle_seed` in `DATASETS`), and on the 200 random orders of Sections 10, 15 and 16 the same
orders (`shuffle_seed` and the seeds 10,000 to 10,198).
