# Lean formalization of the proofs in `main.tex`

This folder contains a Lean 4 formalization of the mathematical results of the paper
"Strength in Numbers? Cost-Optimal LLM Ensembles under Correlated Errors".
All proofs are complete: the build contains no `sorry`, and an axiom audit confirms that every
declaration depends only on the three standard axioms of Lean and Mathlib.

The modules `Marginal.lean` and `Curse.lean` (12 December 2026) formalize the results of Section 3
and Appendix A (Proposition 1, Lemma A.1, Example A.1 and the structural claim of Appendix A.5).
The other modules (11 December 2026) formalize Sections 2, 4 and 5 and Appendices B and C.

## Build and audit

```
lake build                  # about 2.5 minutes once Mathlib is available
lake env lean Audit.lean    # axiom audit
```

The audit prints

```
1870 declarations checked: every one depends only on propext, Classical.choice and Quot.sound.
```

and reports an error for any declaration that depends on another axiom, in particular on `sorryAx`,
the axiom behind `sorry`. The modules in `CertifiedEnsembles/` use no `axiom`, `sorry`, `admit`,
`native_decide`, `implemented_by` or `unsafe`.

Toolchain: Lean `v4.30.0` and Mathlib `v4.30.0` (`lean-toolchain`, `lakefile.toml`). Run
`lake exe cache get` before the first `lake build` to download the compiled Mathlib (about two
minutes); the build of this project then takes about two minutes.

## What is trusted

- The Lean kernel and Mathlib.
- Two results that the paper cites from the literature. They are not axioms. Each enters as an
  explicit hypothesis of the theorems that use it, so every statement shows whether it relies on it.
  - `EBSInequality` (`FiniteProb.lean`) is Lemma B.1, the empirical Bernstein–Serfling inequality of
    Bardenet and Maillard (2015, Theorem 4.3), <https://arxiv.org/abs/1309.4029>.
  - `EmpBernsteinIID` (`DiscProb.lean`) is Lemma C.2, the empirical Bernstein inequality of
    Audibert, Munos and Szepesvári (2009, Theorem 1),
    <https://sites.ualberta.ca/~szepesva/papers/ucbtuned-journal.pdf>.
- Hoeffding's lemma for bounded random variables, which Mathlib proves
  (`ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero`). Proposition 1(a) uses it through
  `Curse.two_point_hoeffding`, so that the Hoeffding inequality in its proof is proved, not assumed.
- The statements. A formal proof certifies the statement as it is written in Lean.
  `Coverage.md` maps every result of the paper to its Lean statement and lists what is not
  formalized, and `Findings.md` lists where the Lean statements differ from the paper and what the
  formalization found.

## Files

The modules are in the folder `CertifiedEnsembles/`, and `Audit.lean` is in this folder.

| File | Content |
|---|---|
| `Basic.lean` | the constant `κ`, the finite-population correction `ρ`, the radius `rad`, averages and sample variances |
| `Voting.lean` | Lemma 1 (sequential execution), for labels and for free text with a judge |
| `FiniteModel.lean` | the finite stream in a fixed order: estimates, certification, incumbents, lookahead test |
| `FiniteDet.lean` | Proposition 2, the deterministic part of Theorem 1, Lemmas 2 and 3 |
| `Ladder.lean` | the checkpoints and tested checkpoints of Section 4.3 |
| `FiniteRegret.lean` | the deterministic part of Theorem 2 |
| `Separated.lean` | Lemmas B.3 and B.4 and the deterministic part of Theorem 3 |
| `Sampling.lean` | uniformly random orders of a finite population |
| `FiniteProb.lean` | Lemma B.1 (hypothesis), Lemma B.2 and Theorems 1, 2 and 3 under the random order |
| `KL.lean` | relative entropy, total variation, Pinsker's inequality and the laws of the hard instances |
| `LowerFinite.lean` | Definition B.1, Lemma B.5 and Theorems 4 and 5 |
| `DiscModel.lean`, `DiscDet.lean` | the discounted stream of Appendix C and the deterministic parts of Proposition C.1 |
| `DiscMarkov.lean` | Lemma C.1 and Proposition C.2(a) and (b) |
| `DiscProb.lean` | Lemma C.2 (hypothesis), Lemma C.3 and Proposition C.1 |
| `LowerDisc.lean` | Lemma C.4, Proposition C.2(c) and the discounted counterparts of Theorems 4 and 5 |
| `Marginal.lean` | instances with structured labels and a reference label (correct label or response of the benchmark model), Lemma A.1 and the structural claim of Appendix A.5 |
| `Curse.lean` | the independence model of Section 3.1, Hoeffding's inequality, the inequality of Section 3.4, Proposition 1 (for the accuracy and for the agreement) and Example A.1 |
| `Misc.lean` | the accuracy bound of Section 2, the inequality in Proposition A.1(a), and smaller claims of Appendices B.1 and C.1 |
| `Audit.lean` | the axiom audit |

Declarations in the modules of 11 December carry the numbers of the version of the paper of
9 December, for example `theorem1`, `lemmaA5_3` and `propB2_c`; its Appendices A and B are now
Appendices B and C, so that `lemmaA5_3` now proves Lemma B.5(3). The declarations of `Marginal.lean` and `Curse.lean`
are named after the labels of the paper (`marginal_a`, `curse_b`, `exampleMarginal`), which do not
change when results are renumbered. `Coverage.md` gives the current number of every result.
