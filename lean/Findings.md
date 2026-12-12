# Findings of the formalization

Sections 1 to 5 are the findings of 9 December. Their result numbers have been changed to those of
the version recorded in `Coverage.md`: the former Appendices A and B are now Appendices B and C, and
the former Proposition 1 is now Proposition A.1. Section 6 reports the formalization of the results
added to Section 3 and Appendix A (12 December 2026).

## 1. Two assumptions that the paper left implicit

The paper now states the first assumption, and the second assumption holds in its setting.

- **Lemma 1 needs at least one possible label.** Without labels, the condition "no answer can
  still collect `n` votes" holds after the first call, so that the sequential execution may call
  fewer than `|𝓢| − n + 1` members. For example, the execution of three members with threshold two
  stops after one call. `Voting.lemma1` therefore assumes `[Nonempty Y]`, and Appendix B.2 of the
  paper now defines the set of labels as finite and nonempty.
- **Lemma C.1(a) and Proposition C.2(a), (b) need a countable set of ensembles.** For an
  uncountable set, the realized cost and the realized agreement of a procedure need not be
  measurable, and the three statements can fail. A counterexample takes the real line both as the
  set of ensembles and as the space of the randomization of the procedure. This space carries the
  countable–cocountable σ-algebra, and the procedure deploys, without exploring, the ensemble that
  its randomization names. The Lean statements assume `[Countable E]`. The set of ensembles in the
  paper is finite.

## 2. Corrections that the formalization prompted

Writing the Lean statements exposed the following gaps and imprecisions in the proofs. The proof
revision of 9 December 2026 corrected them in `main.tex`, and the Lean proofs follow the revised
versions.

- **Theorem 3 for `c_max = 0`.** The proof showed that `e⋆` is the incumbent at checkpoint `i_Δ`
  through the strict inequality `c(e⋆) + ¾Δc_max < c(e⋆) + Δc_max`, which fails for `c_max = 0`.
  The revised proof treats this case first: all costs vanish, so that the algorithm stops at the
  first checkpoint and the regret is zero. The proof of Proposition C.1 now treats the case in the
  same way.
- **Lemma B.1** now names the theorem of Bardenet and Maillard (2015) that it restates, Theorem 4.3,
  together with its conditions `N ≥ 2` and `1 ≤ m ≤ N`. The proof of Lemma B.2 checks these
  conditions for every application, including the blocks of queries between two checkpoints.
- **Lemma B.3** now states the condition `N ≥ m` of its second claim.
- **The number of checkpoints.** The argument for `R ≤ R̄` in Appendix B.3 now covers `R = 1`.
- **Definition B.1** now requires the randomization of a procedure to be independent of the
  random order of the queries. The proofs of the lower bounds use this independence.
- **Lemma B.5** now specifies the label that the candidate model returns on the queries on which it
  disagrees with the benchmark model.
- **Proposition C.1.** Before it applies the bound to the regret, the proof now notes that
  `e† = e⋆` or that `e†` has the same cost as `e⋆`, as the proof of Theorem 2 does.

The revision also simplified one step of the proof of Theorem 4. The proof now bounds `kl(p, q)`
from below by `p log(1/q) − log 2`, where it previously used the monotonicity of `kl` in both
arguments. Both arguments are correct. The new one needs a single inequality, which Lean proves as
`klB_ge`.

A second revision on the same day dropped the condition `1/T ≤ α/8` from Lemma B.5 and the
threshold `T ≥ 8/α` from the proofs of Theorems 4 and 5. The condition follows from the conditions
`2/T ≤ Δ` and `Δ ≤ Δ_α ≤ α/8`, which give `1/T ≤ α/16`, and the Lean proofs never used it. The
Lean statements (`Lower.A5Hyp`, `Lower.theorem4`, `Lower.theorem5`) no longer contain it either.

## 3. Hypotheses that the proofs do not need

The Lean proofs never use the following hypotheses, so that the results hold without them.

- Lemma 3 (`FiniteModel.lemma3`, `DiscModel.lemma3`): the rule `hinc` that selects the incumbent.
  The lemma holds for any choice of the ensembles `ê_i`.
- Theorem 2, deterministic part (`FiniteModel.thm2_det`, `DiscModel.thm2_det`): the minimality
  `hdagmin` of `e†`. The bound holds for every ensemble `e†` with `a(e†) ≥ α + Γ`.
- Theorem 3, deterministic part (`FiniteModel.thm3_det`, `DiscModel.thm3_det`): the minimality
  `hstar_min` of `e⋆` among the ensembles with `a(e) ≥ α`, which follows from the separation
  conditions.
- Theorem 3 and the corresponding part of Proposition C.1 (`Population.theorem3`,
  `DiscPopulation.propB1_separated`): `λ > 0`.
- Proposition C.2(a), equivalences (`propB2_a_equiv`): `α > 0`.
- Lemma C.4(2)–(5): some of the bounds on `α` and `Δ`.

## 4. A stronger statement

Lemma B.4 (`FiniteModel.lemmaA4`) holds for every checkpoint after `i`, not only for the tested
checkpoints in `𝓙_i`.

## 5. Numerical constants checked in Lean

- `144 κ² ≤ 2858` for `κ = 7/3 + 3/√2`, since `144 κ² = 1432 + 1008 √2` and `√2 < 1.4143`
  (`kappa_sq_le`).
- `2κ < 9` and `6κ ≥ 1` (`two_kappa_lt_nine`, `one_le_six_kappa`).
- In the proof of Theorem 4, `8 Λ_α Δ² ≤ 1152 · 0.042² < log 8`, so that the number
  `m = ⌊log(1/δ)/(8 Λ_α Δ²)⌋` in that proof is at least one.

## 6. The results added to Section 3 and Appendix A

`Marginal.lean` and `Curse.lean` formalize Proposition 1, Lemma A.1, Example A.1, the inequality of
Section 3.4 and the structural claim of Appendix A.5. Every statement holds as the paper writes it,
and the formalization required no change of a proof. It found the following.

- **The sentence after Lemma A.1 claims more than parts (a) and (c) show.** The paper writes: "For
  members with a common share `u` and `|𝓢|u ≤ 1`, parts (a) and (c) show that `u(e)` can lie
  anywhere in an interval whose width is `0` for a single model, `u` for a unanimity rule and almost
  `2u` for a bare majority of a large set of models." Part (a) gives an upper bound and part (c)
  shows that the lower end `0` is attained by ensembles with `n ≥ 2`. Neither shows that the upper
  end is attained, nor that the values in between are. For a unanimity rule, the instance of part
  (b) attains the upper end `u`; for a bare majority, attainment is the sharpness result of Rüger
  (1978) that the paper cites one sentence earlier; and only values on the grid of multiples of
  `1/T` can be attained. A precise wording: "For members with a common share `u` and `|𝓢|u ≤ 1`,
  `u(e)` thus ranges from `0`, which part (c) attains for `n ≥ 2`, to the bound of part (a), which
  \citet{ruger1978} shows to be attained: the range has width `0` for a single model, `u` for a
  unanimity rule and almost `2u` for a bare majority of a large set of models." This wording was
  adopted in `main.tex` on 12 December 2026.
- **Hypotheses that the proofs do not need.** Lemma A.1(a) holds for every threshold `n` and every
  set of `|𝓢| - n + j` members, not only for ensembles and the members with the smallest shares
  (`marginal_a`). Proposition 1(a) holds for any set `𝓔'` of ensembles that contains the bare
  majority of `𝓢`; it needs neither `𝓔' ⊆ 𝓔 ∖ {0}` nor `ê ∈ 𝓔'` (`curse_a`). Part (b) uses that
  `ê` is a nontrivial ensemble, to bound its accuracy by `1 - u_min`.
- **The order statistic of Lemma A.1(b).** Lean states `u(e') = u'_{[|𝓢'|-n'+1]}` without sorting,
  as `m ≤ T u(e')` if and only if at least `n'` members have `m ≤ T u(k)`, for every `m ≥ 1`
  (`nested_char`). This needs `n' ≥ 1`, which every nontrivial ensemble satisfies.
- **The instance of Lemma A.1(b) for the agreement.** For `r_t = y_{0t}`, the benchmark model of
  the constructed instance always returns the label `A`, so that its share of invalid responses
  changes. The paper claims only that its accuracy and its costs are unchanged, and the predicted
  agreement of Appendix A.5 does not depend on it, so that the claims of Appendix A.5 hold.
- **Example A.1 and the sequential execution.** The cost `T(2c + 2uc₀)` of the unanimity rule is
  the cost of its sequential execution, since a unanimity rule of two members whose first member
  returns a valid label calls the second member as well (`exampleMarginal_seqCost`, with the
  definitions of `Voting.lean`).
- **Proposition A.1(b).** The version of 12 December restricted the claim on bare majorities to odd sets of at least
  three members. The restriction is needed: for two members, the bare majority is the unanimity
  rule, which is correct with probability `p² + φp(1 - p)` and thus increases in `φ`. Part (b)
  remains cited and is not formalized.
