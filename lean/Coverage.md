# Coverage: results of the paper and their Lean statements

Version of the paper: `main.tex` with SHA-256
`9b232221f48f37aef6be898511ed75b1b33f397767f64938ce17afcc2e6316aa` (12 December 2026). Result and equation numbers refer to this
version. All Lean names below are in the namespace `CertifiedEnsembles`.

The formalization of 11 December recorded the version of 9 December (SHA-256
`25e3217e35d5dcb16de0927b727ee8a72f076bd3b06dcadea87bbc8b1d56c632`). The later version kept the statements of
all results that it formalizes unchanged (checked environment by environment against the
`main.tex` of 11 December), inserted a new Appendix A (supplement to Section 3), so that the former
Appendices A and B are now Appendices B and C, and moved the former Proposition 1 to Proposition A.1. The
names of his declarations (`theorem1`, `lemmaA5_3`, `propB2_c` and so on) keep his numbers; the
tables below give the current ones.

## Main text

| Paper | Lean | File | Note |
|---|---|---|---|
| Section 2: an agreement of at least `α` implies an accuracy of at least `p₀ + α − 1` | `accuracy_ge` | Misc | |
| Proposition A.1(a), the inequality that follows from Jensen's inequality | `prop1a` | Misc | the cited claims are not formalized (see below) |
| Lemma 1 (sequential execution) | `Voting.lemma1`, `FreeText.lemma1` | Voting | for a nonempty set of labels, as Appendix B.2 states (Findings 1) |
| Proposition 2(i)–(iii) | `FiniteModel.prop2_i_agree`, `FiniteModel.prop2_i_cost`, `FiniteModel.prop2_ii`, `FiniteModel.prop2_iii` | FiniteDet | on the event `𝒢`, for any checkpoints and any incumbents |
| Theorem 1 (agreement) | `Population.theorem1`; deterministic part `FiniteModel.agreement` | FiniteProb, FiniteDet | assumes `EBSInequality` |
| Remark 1 (the guarantee holds for every rule that deploys a certified ensemble) | `Population.theorem1_certified` | FiniteProb | assumes `EBSInequality` |
| Lemma 2 (exploration cap) | `FiniteModel.lemma2` | FiniteDet | |
| Lemma 3 (stopping) | `FiniteModel.lemma3` | FiniteDet | |
| Theorem 2 (worst-case regret) | `Population.theorem2`; deterministic parts `FiniteModel.thm2_det`, `FiniteModel.thm2_reg`; explicit rate `thm2_rate` | FiniteProb, FiniteRegret | assumes `EBSInequality` |
| Theorem 3 (separated instances) | `Population.theorem3`; deterministic part `FiniteModel.thm3_det` | FiniteProb, Separated | assumes `EBSInequality` |
| Theorem 4 (lower bound on separated instances) | `Lower.theorem4` | LowerFinite | with the thresholds and constants of Appendix B.5 |
| Theorem 5 (worst-case lower bound) | `Lower.theorem5` | LowerFinite | with the thresholds and constants of Appendix B.5 |
| The checkpoints (6) and the tested checkpoints (7) | `IsLadder.basic`, `IsLadder.R_mem_J`, `IsLadder.level_mem_J`, `IsLadder.R_le`, `capOf_le`, `capOf_lt` and others | Ladder | the facts that Section 5.2 and Appendix B.3 use, including `R ≤ R̄` for `R = 1` |

## Section 3 and Appendix A (added on 12 December 2026)

The names are in the namespaces `Marginal` (file `Marginal.lean`) and `Curse` (file `Curse.lean`).
An instance (`Marginal.Instance`) records the responses of the candidate models and of the
benchmark model (`none` is an invalid response), the correct labels and the costs on `T` queries;
the reference label `r_t` of Appendix A.4 is `Ref.correct` (the correct label) or `Ref.bench`
(the response of the benchmark model). Shares are counts divided by `T`.

| Paper | Lean | File | Note |
|---|---|---|---|
| Section 3.1: the independence model and the predicted accuracy `ν(e)` | `Curse.law`, `Curse.pred`, `Curse.nu` | Curse | `nu` with `Ref.bench` and fallback weight one is the predicted agreement of Appendix A.5 |
| Section 3.4: `ν(ê) - x(ê) ≥ ν(e) - x(e) - [x(ê) - x(e)]` | `Curse.overstatement_ge` | Curse | |
| Proposition 1(a) | `Curse.curse_a`; for any set of independent members `Curse.pred_ge_hoeffding` | Curse | Hoeffding's inequality is proved (`hoeffding_majority`, from Mathlib's Hoeffding lemma) |
| Proposition 1(b) | `Curse.curse_b` | Curse | the instance is that of Lemma A.1(b) |
| Lemma A.1(a) | `Marginal.marginal_a` (counts), `Marginal.marginal_a_share` (shares) | Marginal | for every set of `|𝓢| - n + j` members; the paper takes the members with the smallest shares |
| Lemma A.1(b) | `Marginal.marginal_b`, `Marginal.nested_char` | Marginal | the order statistic is characterized by `m ≤ W_{e'} ↔ n' ≤ #{k ∈ 𝓢' : m ≤ W_k}` for `m ≥ 1` |
| Lemma A.1(c) | `Marginal.marginal_c` | Marginal | |
| Appendix A.4, after Lemma A.1: in the instance of part (b), an ensemble meets the target only if at least `|𝓢| - n + 1` of its members meet it on their own | `Marginal.meets_only_if` | Marginal | |
| Appendix A.4: `u_{et} = (1 - f_{et}) 𝟙{y_{et} ≠ r_t}`, and `u_{et} = 1 - a_{et}` for `r_t = y_{0t}` | `Marginal.uE_iff`, `Marginal.hit_add_WE_bench` | Marginal | |
| Example A.1 | `Curse.exampleMarginal`, `Curse.exampleMarginal_seqCost`, `Curse.exampleMarginal_cost`, `Curse.exampleMarginal_worst` | Curse | `exampleMarginal_seqCost` shows with the sequential execution of `Voting` that the unanimity rule calls both members |
| Appendix A.5: the unanimity rule of all candidate models has the highest agreement among the ensembles other than the trivial ensemble, under any joint distribution of the answers | `Marginal.agreement_unanimity_max` | Marginal | |
| Appendix A.5: Proposition 1 for the agreement | `Curse.curse_a`, `Curse.curse_b` with `Ref.bench` | Curse | |

## Appendix B (formerly Appendix A)

| Paper | Lean | File | Note |
|---|---|---|---|
| Lemma B.1 (Bardenet and Maillard, 2015, Theorem 4.3) | hypothesis `EBSInequality` | FiniteProb | cited, not proved |
| Lemma B.2 (calibration event) | `Population.lemmaA2_good`, `Population.lemmaA2_goodAgree` | FiniteProb | assumes `EBSInequality` |
| Appendix B.1: the supremum in the definition (B.3) of the lookahead set is attained at an endpoint of the lookahead interval | `FiniteModel.aLowQ_aHat`, `FiniteModel.convex_aLowQ`, `FiniteModel.sSup_aLowQ` | Misc | |
| Lemma B.3 (block radius) | `lemmaA3_block`, `lemmaA3_var` | Separated | |
| Lemma B.4 (uniform error bounds) | `FiniteModel.lemmaA4` | Separated | for every later checkpoint, not only the tested ones (Findings 4) |
| Definition B.1 (explore-then-commit procedures, uniform safety) | `Lower.Procedure`, `Lower.UniformlySafe` | LowerFinite | for the two-model instances of the lower bounds |
| Lemma B.5(1)–(5) (two-point instance) | `Lower.lemmaA5_1`, `Lower.lemmaA5_2`, `Lower.lemmaA5_3`, `Lower.lemmaA5_4`, `Lower.lemmaA5_5`, `Lower.lemmaA5_5_test` | LowerFinite, KL | |
| Two facts about uniformly random orders, used in the proofs of Lemma B.2 and Lemma B.5(4) | `card_shift_le`, `urnProb_eq` | Sampling | |

## Appendix C (formerly Appendix B)

| Paper | Lean | File | Note |
|---|---|---|---|
| Lemma C.1(a), (b) | `DiscPopulation.lemmaB1_markov`, `DiscPopulation.lemmaB1_a`, `DiscPopulation.lemmaB1_b`, `DiscPopulation.lemmaB1_b_fixed` | DiscMarkov | (a) for a countable set of ensembles (Findings 1) |
| Lemma C.2 (Audibert, Munos and Szepesvári, 2009, Theorem 1) | hypothesis `EmpBernsteinIID` | DiscProb | cited, not proved |
| Proposition C.2(a), (b) | `DiscPopulation.propB2_a_formula`, `propB2_a_equiv`, `DiscPopulation.propB2_b` | DiscMarkov | the formula and (b) for a countable set of ensembles (Findings 1) |
| Proposition C.2(c) | `Lower.propB2_c`, `Lower.theorem4H_realized`, `Lower.theorem5H_realized` | LowerDisc | |
| Lemma C.3 (calibration event) | `DiscPopulation.lemmaB3_prob`; properties (D), (L) and (C) in `DiscModel.propD_agree`, `DiscModel.propD_cost`, `DiscModel.propL`, `DiscModel.propC` | DiscProb, DiscDet | assumes `EmpBernsteinIID` |
| Lemma C.4(1)–(5) (two-point instance) | `Lower.lemmaB4_1`, `Lower.lemmaB4_2`, `Lower.lemmaB4_3`, `Lower.lemmaB4_4`, `Lower.lemmaB4_5`, `Lower.lemmaB4_law` | LowerDisc, KL | |
| Proposition C.1, upper bounds | `DiscPopulation.propB1_agreement`, `DiscPopulation.propB1_regret`, `DiscPopulation.propB1_separated` | DiscProb | assumes `EmpBernsteinIID` |
| Proposition C.1, deterministic parts of the upper bounds | `DiscModel.agreement`, `DiscModel.lemma2`, `DiscModel.lemma3`, `DiscModel.thm2_det`, `DiscModel.thm2_reg`, `DiscModel.thm2_rate`, `DiscModel.lemmaA4`, `DiscModel.thm3_det`, `lemmaA3H_block`, `lemmaA3H_var` | DiscDet | |
| Proposition C.1, lower bounds | `Lower.theorem4H`, `Lower.theorem5H` | LowerDisc | |
| Appendix C.1: the radius `rad_H` is nondecreasing in `σ²` and `b` and nonincreasing in `m` | `radH_mono`, `radH_antitone_m` | Misc | |

## Not formalized

- Lemmas B.1 and C.2, which the paper cites. They enter as hypotheses, as `README.md` describes.
- The claims of Proposition A.1 that the paper attributes to the literature: the limit in part (a)
  (Ladha, 1993), the monotonicity in part (a) (Berg, 1993) and part (b) (Kaniovski, 2010; Kaniovski
  and Zaigraev, 2011). Only the inequality in part (a) that follows from Jensen's inequality is
  formalized. The version of 12 December restricted the claim on bare majorities in part (b) to odd sets of at least
  three members and the claim on adding models to adding two models to a set of odd size; this
  part remains cited.
- The sharpness of the bound in Lemma A.1(a), which the paper attributes to Rüger (1978), and the
  sentence after Lemma A.1 that `u(e)` can lie anywhere in an interval (Findings 6).
- Claims in `O(·)`, `Õ(·)` or `Ω(·)` notation, such as the order of `Γ` in (12), the rate after
  Theorem 2 and the statements of Theorems 4 and 5 in the main text. Lean proves the explicit
  bounds from which they follow (`thm2_rate`, `Lower.theorem4`, `Lower.theorem5`).
- The discussion after Proposition C.2 of running the algorithm with the target `α + ρ_γ(δ')`.
- The empirical findings of Section 3 and Appendix A (the tables of Section 3 and Appendix A),
  the experiments of Section 6 and Appendix D, and the generator of the synthetic data.

## Modeling choices

- The finite stream. The random order is a uniformly random permutation of `Fin T`. The
  randomization of a procedure is drawn independently of the order, as Definition B.1 requires.
- The discounted stream. `DiscPopulation.Valid` requires binary agreement indicators and the
  bounds `0 ≤ c_{et} ≤ call_t ≤ c_max` for every query, whereas Appendix C requires them almost
  surely. Scores that satisfy them almost surely can be changed on a null set of queries so that
  they satisfy them everywhere. With probability one, no query of the stream falls into this null
  set, so the change affects no probability in Appendix C.
- Section 3 and Appendix A. The responses of the models are `Option Y` with `none` for an
  invalid response, and the ensemble returns a label with at least `n` votes and the response of the
  benchmark model otherwise, as in (B.5). The predicted accuracy fixes one correct label `ys`; by
  the symmetry of the independence model it does not depend on this choice. The candidate models
  are `Fin K`, and part (c) of Lemma A.1 places the blocks of the members in the order of their
  indices.
- Example A.1. The two candidate models are `Fin 2`, and their costs and the cost of the
  benchmark model are constant across queries, as in the example.
