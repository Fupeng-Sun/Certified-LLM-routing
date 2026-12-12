import CertifiedEnsembles.Marginal
import CertifiedEnsembles.Voting

/-!
# Proposition 1: the optimizer's curse under independence

The independence model of Section 3.1 treats the responses of the models as independent. A
model with accuracy `p` and share `v` of invalid responses returns the correct label with
probability `p`, an invalid response with probability `v`, and each of the `|𝒴| - 1` wrong labels
with probability `(1 - p - v)/(|𝒴| - 1)`. The predicted accuracy `ν(e)` of an ensemble `e = (𝓢, n)`
is the probability that at least `n` members return the correct label plus `p₀` times the
probability that no label has `n` votes (`pred`). By symmetry it does not depend on which label is
correct; `pred` fixes one, `ys`.

* `pred_ge_hoeffding`: the predicted accuracy of a bare majority is at least
  `1 - exp(-2|𝓢|(p̄_𝓢 - 1/2)²)` (Hoeffding's inequality, proved here from Hoeffding's lemma in
  Mathlib).
* `curse_a`, `curse_b`: Proposition 1(a) and (b), for the accuracy and, in the form stated in
  Appendix A.5, for the agreement with the benchmark model.
* `overstatement_ge`: the inequality of Section 3.4 that precedes Proposition 1.
* `exampleMarginal`: Example A.1.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped Classical

namespace CertifiedEnsembles

namespace Curse

/-! ## Hoeffding's inequality for independent Bernoulli variables -/

/-- Hoeffding's lemma for a Bernoulli variable `ξ` with mean `p`:
`E[exp(λ(p - ξ))] = p e^{λ(p-1)} + (1-p) e^{λp} ≤ e^{λ²/8}`, from Mathlib's Hoeffding lemma. -/
theorem two_point_hoeffding {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 < l) :
    p * Real.exp (l * (p - 1)) + (1 - p) * Real.exp (l * p) ≤ Real.exp (l ^ 2 / 8) := by
  set μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true
    + ENNReal.ofReal (1 - p) • Measure.dirac false with hμ
  haveI h1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := by
    constructor; simp
  haveI h2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := by
    constructor; simp
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = p * f true + (1 - p) * f false := by
    intro f
    rw [hμ, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [hμ]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  set X : Bool → ℝ := fun b => p - (if b then 1 else 0) with hX
  have h := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := X)
    (a := p - 1) (b := p) (t := l)
    (Measurable.aemeasurable (measurable_of_countable _))
    (Filter.Eventually.of_forall (fun b => by cases b <;> simp [hX]))
    (by rw [hint]; simp [hX]; ring) hl
  have hm : mgf X μ l = p * Real.exp (l * (p - 1)) + (1 - p) * Real.exp (l * p) := by
    unfold mgf
    rw [hint]
    simp only [hX, if_true, Bool.false_eq_true, if_false, sub_zero]
  rw [hm] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ‖p - (p - 1)‖₊ = 1 := by
    rw [show p - (p - 1) = 1 by ring]; simp
  rw [this]
  push_cast
  ring

/-- The law of independent Bernoulli variables with means `p i`, on the vectors of outcomes. -/
noncomputable def bern {ι : Type*} [Fintype ι] (p : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∏ i, if b i then p i else 1 - p i

/-- The number of ones in a vector of outcomes. -/
noncomputable def ones {ι : Type*} [Fintype ι] (b : ι → Bool) : ℕ :=
  (univ.filter fun i => b i = true).card

theorem bern_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (b : ι → Bool) : 0 ≤ bern p b :=
  prod_nonneg (fun i _ => by split_ifs <;> linarith [hp0 i, hp1 i])

theorem sum_bern {ι : Type*} [Fintype ι] (p : ι → ℝ) : ∑ b, bern p b = 1 := by
  unfold bern
  have h := Fintype.prod_sum (fun i (c : Bool) => if c = true then p i else 1 - p i)
  simp only at h
  rw [← h]
  simp

/-- **Hoeffding's inequality** for independent Bernoulli variables with means `p i` and
`|ι| = m ≥ 1` variables whose mean `p̄` exceeds `1/2`: the probability that at most half of them
equal one is at most `exp(-2m(p̄ - 1/2)²)`. -/
theorem hoeffding_majority {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hm : 0 < Fintype.card ι)
    (hbar : 1 / 2 < (∑ i, p i) / Fintype.card ι) :
    ∑ b, bern p b * (if ones b < Fintype.card ι / 2 + 1 then 1 else 0)
      ≤ Real.exp (-2 * Fintype.card ι * ((∑ i, p i) / Fintype.card ι - 1 / 2) ^ 2) := by
  set m := Fintype.card ι with hmdef
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℝ := ∑ i, p i - m / 2 with hs
  have hs_pos : 0 < s := by
    rw [lt_div_iff₀ hm'] at hbar
    linarith
  set l : ℝ := 4 * s / m with hl
  have hl_pos : 0 < l := by positivity
  -- the indicator is at most `exp(l(Σ(p_i - b_i) - s))`
  have hind : ∀ b : ι → Bool, (if ones b < m / 2 + 1 then (1 : ℝ) else 0) ≤
      Real.exp (l * (∑ i, (p i - if b i then 1 else 0) - s)) := by
    intro b
    split_ifs with h
    · apply Real.one_le_exp
      apply mul_nonneg hl_pos.le
      have hones : (∑ i, (if b i then (1 : ℝ) else 0)) = ones b := by
        unfold ones
        rw [card_filter]
        push_cast
        rfl
      have hle : (ones b : ℝ) ≤ m / 2 := by
        have h2 : 2 * ones b ≤ m := by omega
        have : (2 : ℝ) * ones b ≤ m := by exact_mod_cast h2
        linarith
      rw [sum_sub_distrib, hones, hs]
      linarith
    · exact (Real.exp_pos _).le
  have hprod := Fintype.prod_sum (fun i (c : Bool) =>
    (if c = true then p i else 1 - p i) * Real.exp (l * (p i - if c = true then 1 else 0)))
  simp only at hprod
  calc ∑ b, bern p b * (if ones b < m / 2 + 1 then 1 else 0)
      ≤ ∑ b, bern p b * Real.exp (l * (∑ i, (p i - if b i then 1 else 0) - s)) :=
        sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hind b) (bern_nonneg hp0 hp1 b))
    _ = ∑ b : ι → Bool, Real.exp (-(l * s)) * ∏ i, ((if b i = true then p i else 1 - p i) *
          Real.exp (l * (p i - if b i = true then 1 else 0))) := by
        refine sum_congr rfl (fun b _ => ?_)
        unfold bern
        rw [mul_sub, Real.exp_sub, mul_sum, Real.exp_sum, prod_mul_distrib, Real.exp_neg]
        simp only [mul_sub]
        ring
    _ = Real.exp (-(l * s)) * ∏ i, (p i * Real.exp (l * (p i - 1)) +
          (1 - p i) * Real.exp (l * p i)) := by
        rw [← mul_sum, ← hprod]
        congr 1
        refine prod_congr rfl (fun i _ => ?_)
        rw [Fintype.sum_bool]
        simp
    _ ≤ Real.exp (-(l * s)) * ∏ _i : ι, Real.exp (l ^ 2 / 8) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply prod_le_prod
        · intro i _
          have := hp0 i; have := hp1 i
          exact add_nonneg (mul_nonneg (hp0 i) (Real.exp_pos _).le)
            (mul_nonneg (by linarith) (Real.exp_pos _).le)
        · intro i _
          exact two_point_hoeffding (hp0 i) (hp1 i) hl_pos
    _ = Real.exp (-2 * m * ((∑ i, p i) / m - 1 / 2) ^ 2) := by
        rw [prod_const, card_univ, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [hl, hs]
        field_simp
        ring

/-! ## The independence model -/

variable {Y : Type*} [Fintype Y]

/-- The law of the response of one model under independence, with accuracy `p`, share `v` of
invalid responses and correct label `ys`. -/
noncomputable def law (p v : ℝ) (ys : Y) : Option Y → ℝ
  | none => v
  | some y => if y = ys then p else (1 - p - v) / ((Fintype.card Y : ℝ) - 1)

/-- The predicted accuracy of an ensemble with members `ι`, accuracies `p`, shares `v` of invalid
responses, threshold `n` and accuracy `p₀` of the benchmark model: the probability that at least
`n` members return the correct label `ys` plus `p₀` times the probability of a fallback. -/
noncomputable def pred {ι : Type*} [Fintype ι] (p v : ι → ℝ) (p₀ : ℝ) (n : ℕ) (ys : Y) : ℝ :=
  ∑ x : ι → Option Y, (∏ i, law (p i) (v i) ys (x i)) *
    ((if n ≤ (univ.filter fun i => x i = some ys).card then 1 else 0) +
      p₀ * (if ∀ y, (univ.filter fun i => x i = some y).card < n then 1 else 0))

namespace CurseAux

theorem law_nonneg {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hpv : p + v ≤ 1) (hY : 2 ≤ Fintype.card Y)
    (ys : Y) (o : Option Y) : 0 ≤ law p v ys o := by
  have hY' : (1 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  cases o with
  | none => exact hv
  | some y =>
    show 0 ≤ (if y = ys then p else (1 - p - v) / ((Fintype.card Y : ℝ) - 1))
    split_ifs
    · exact hp
    · apply div_nonneg <;> linarith

/-- The probability of the correct label, and of any other response. -/
theorem sum_law (p v : ℝ) (hY : 2 ≤ Fintype.card Y) (ys : Y) (c : Bool) :
    ∑ o : Option Y, law p v ys o * (if decide (o = some ys) = c then 1 else 0) =
      if c then p else 1 - p := by
  have hY' : (1 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  rw [Fintype.sum_option]
  cases c with
  | true =>
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, if_false, mul_zero, zero_add,
      Option.some.injEq, decide_eq_true_eq, if_true]
    rw [sum_eq_single ys]
    · simp [law]
    · intro y _ hy; simp [hy]
    · simp
  | false =>
    simp only [reduceCtorEq, decide_false, if_true, mul_one, Option.some.injEq,
      decide_eq_false_iff_not, Bool.false_eq_true, if_false]
    have : ∑ y : Y, law p v ys (some y) * (if ¬ y = ys then 1 else 0)
        = ∑ y ∈ univ.erase ys, (1 - p - v) / ((Fintype.card Y : ℝ) - 1) := by
      rw [← sum_erase_add _ _ (mem_univ ys)]
      simp only [not_true_eq_false, if_false, mul_zero, add_zero]
      refine sum_congr rfl (fun y hy => ?_)
      have hy' : y ≠ ys := ne_of_mem_erase hy
      simp [law, hy']
    rw [this, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    have hne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
    rw [Nat.cast_sub (by omega)]
    simp only [law, Nat.cast_one]
    field_simp
    ring

/-- The correctness indicators of the responses under independence are independent Bernoulli
variables with means `p i`: summing the law of the responses over the responses with given
correctness indicators gives the law `bern p`. -/
theorem marginal {ι : Type*} [Fintype ι] (p v : ι → ℝ) (hY : 2 ≤ Fintype.card Y) (ys : Y)
    (G : (ι → Bool) → ℝ) :
    ∑ x : ι → Option Y, (∏ i, law (p i) (v i) ys (x i)) * G (fun i => decide (x i = some ys)) =
      ∑ b, bern p b * G b := by
  rw [← sum_fiberwise univ (fun x : ι → Option Y => fun i => decide (x i = some ys))]
  refine sum_congr rfl (fun b _ => ?_)
  have hfib : ∑ x ∈ univ.filter (fun x : ι → Option Y => (fun i => decide (x i = some ys)) = b),
      (∏ i, law (p i) (v i) ys (x i)) * G (fun i => decide (x i = some ys)) =
      (∑ x : ι → Option Y, ∏ i, (law (p i) (v i) ys (x i) *
        (if decide (x i = some ys) = b i then 1 else 0))) * G b := by
    rw [sum_mul, sum_filter]
    refine sum_congr rfl (fun x _ => ?_)
    rw [prod_mul_distrib, prod_boole]
    by_cases hx : (fun i => decide (x i = some ys)) = b
    · rw [if_pos hx, hx, if_pos (fun i _ => congrFun hx i)]; ring
    · rw [if_neg hx, if_neg (fun h => hx (funext fun i => h i (mem_univ i)))]; ring
  have hprod := Fintype.prod_sum (fun i (o : Option Y) =>
    law (p i) (v i) ys o * (if decide (o = some ys) = b i then (1 : ℝ) else 0))
  simp only at hprod
  rw [hfib, ← hprod]
  unfold bern
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  exact sum_law (p i) (v i) hY ys (b i)

end CurseAux

open CurseAux

/-- **Hoeffding bound on the predicted accuracy of a bare majority.** For `m = |ι| ≥ 1` members with
accuracies `p i`, shares `v i` of invalid responses (`p i + v i ≤ 1`), mean accuracy `p̄ > 1/2`,
at least two labels and `p₀ ≥ 0`, the predicted accuracy of the bare majority (threshold
`⌊m/2⌋ + 1`) is at least `1 - exp(-2m(p̄ - 1/2)²)`. -/
theorem pred_ge_hoeffding {ι : Type*} [Fintype ι] {p v : ι → ℝ} {p₀ : ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hv0 : ∀ i, 0 ≤ v i) (hpv : ∀ i, p i + v i ≤ 1) (hp₀ : 0 ≤ p₀) (hY : 2 ≤ Fintype.card Y)
    (ys : Y) (hm : 0 < Fintype.card ι) (hbar : 1 / 2 < (∑ i, p i) / Fintype.card ι) :
    1 - Real.exp (-2 * Fintype.card ι * ((∑ i, p i) / Fintype.card ι - 1 / 2) ^ 2)
      ≤ pred p v p₀ (Fintype.card ι / 2 + 1) ys := by
  have hp1 : ∀ i, p i ≤ 1 := fun i => by linarith [hv0 i, hpv i]
  set n := Fintype.card ι / 2 + 1
  -- drop the fallback term
  have h1 : ∑ x : ι → Option Y, (∏ i, law (p i) (v i) ys (x i)) *
      (if n ≤ (univ.filter fun i => x i = some ys).card then 1 else 0) ≤ pred p v p₀ n ys := by
    unfold pred
    refine sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ ?_)
    · have : (0 : ℝ) ≤ p₀ * (if ∀ y, (univ.filter fun i => x i = some y).card < n then 1 else 0) :=
        mul_nonneg hp₀ (by split_ifs <;> norm_num)
      linarith
    · exact prod_nonneg (fun i _ => law_nonneg (hp0 i) (hv0 i) (hpv i) hY ys (x i))
  -- marginalize to the correctness indicators
  have h2 : ∑ x : ι → Option Y, (∏ i, law (p i) (v i) ys (x i)) *
      (if n ≤ (univ.filter fun i => x i = some ys).card then 1 else 0) =
      ∑ b, bern p b * (if n ≤ ones b then 1 else 0) := by
    have := marginal p v hY ys (fun b => if n ≤ ones b then (1 : ℝ) else 0)
    rw [← this]
    refine sum_congr rfl (fun x _ => ?_)
    congr 2
    simp [ones]
  have h3 : ∑ b, bern p b * (if n ≤ ones b then (1 : ℝ) else 0) +
      ∑ b, bern p b * (if ones b < n then 1 else 0) = 1 := by
    rw [← sum_add_distrib]
    calc _ = ∑ b, bern p b := by
          refine sum_congr rfl (fun b _ => ?_)
          by_cases h : n ≤ ones b
          · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
          · rw [if_neg h, if_pos (not_le.mp h)]; ring
      _ = 1 := sum_bern p
  have h4 := hoeffding_majority hp0 hp1 hm hbar
  linarith

/-! ## Proposition 1 for an instance -/

open Marginal

variable {K T : ℕ}

/-- The share `r_k` of candidate model `k` (its accuracy `p_k` for the correct label as reference,
its agreement `q_k` for the response of the benchmark model). -/
noncomputable def share (I : Instance K T Y) (ρ : Ref) (k : Fin K) : ℝ := hitK I ρ k / T

/-- The share of invalid responses of candidate model `k`. -/
noncomputable def invShare (I : Instance K T Y) (k : Fin K) : ℝ := inv I k / T

/-- The weight of a fallback: the accuracy `p₀` of the benchmark model for the accuracy, and one
for the agreement, since a fallback returns the response of the benchmark model. -/
noncomputable def fbWeight (I : Instance K T Y) : Ref → ℝ
  | .correct => benchAcc I / T
  | .bench => 1

/-- The predicted accuracy `ν(e)` (for `Ref.correct`) or the predicted agreement (for
`Ref.bench`, Appendix A.5) of the ensemble `e = (𝓢, n)`. -/
noncomputable def nu (I : Instance K T Y) (ρ : Ref) (ys : Y) (e : Finset (Fin K) × ℕ) : ℝ :=
  pred (fun i : e.1 => share I ρ i) (fun i : e.1 => invShare I i) (fbWeight I ρ) e.2 ys

/-- The realized accuracy `x(e)` (for `Ref.correct`) or agreement `a(e)` (for `Ref.bench`). -/
noncomputable def realized (I : Instance K T Y) (ρ : Ref) (e : Finset (Fin K) × ℕ) : ℝ :=
  hit I ρ e.1 e.2 / T

/-- The mean share `p̄_𝓢` of a set of candidate models. -/
noncomputable def meanShare (I : Instance K T Y) (ρ : Ref) (S : Finset (Fin K)) : ℝ :=
  (∑ k ∈ S, share I ρ k) / S.card

omit [Fintype Y] in
/-- The inequality of Section 3.4: if `ν(ê) ≥ ν(e)`, the overstatement of `ê` is at least that of
`e` minus the advantage of `ê` in realized accuracy. -/
theorem overstatement_ge {νh νe xh xe : ℝ} (h : νe ≤ νh) : νe - xe - (xh - xe) ≤ νh - xh := by
  linarith

omit [Fintype Y] in
theorem share_bounds (I : Instance K T Y) (ρ : Ref) (hT : 0 < T) (k : Fin K) :
    0 ≤ share I ρ k ∧ 0 ≤ invShare I k ∧ share I ρ k + invShare I k ≤ 1 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hp := partition I ρ k
  have hle : (hitK I ρ k : ℝ) + inv I k ≤ T := by exact_mod_cast (by omega : hitK I ρ k + inv I k ≤ T)
  refine ⟨by unfold share; positivity, by unfold invShare; positivity, ?_⟩
  unfold share invShare
  rw [← add_div, div_le_one hT']
  exact hle

/-- **Proposition 1(a)** (and its counterpart for the agreement in Appendix A.5). Let `𝓔'` be a set
of candidate ensembles that contains the bare majority of a nonempty set `𝓢` whose mean share
`p̄_𝓢` exceeds `1/2`, and let `ê` maximize the prediction over `𝓔'`. Then
`ν(ê) ≥ 1 - exp(-2|𝓢|(p̄_𝓢 - 1/2)²)`. -/
theorem curse_a (I : Instance K T Y) (ρ : Ref) (ys : Y) (hY : 2 ≤ Fintype.card Y) (hT : 0 < T)
    (E' : Finset (Finset (Fin K) × ℕ)) {eh : Finset (Fin K) × ℕ}
    (hmax : ∀ e ∈ E', nu I ρ ys e ≤ nu I ρ ys eh) {S : Finset (Fin K)} (hS : S.Nonempty)
    (hSE : (S, S.card / 2 + 1) ∈ E') (hbar : 1 / 2 < meanShare I ρ S) :
    1 - Real.exp (-2 * S.card * (meanShare I ρ S - 1 / 2) ^ 2) ≤ nu I ρ ys eh := by
  refine le_trans ?_ (hmax _ hSE)
  have hb := fun k => share_bounds I ρ hT k
  have hfb : 0 ≤ fbWeight I ρ := by
    cases ρ
    · unfold fbWeight; positivity
    · unfold fbWeight; norm_num
  have hcard : Fintype.card S = S.card := Fintype.card_coe S
  have hsum : ∑ i : S, share I ρ i = ∑ k ∈ S, share I ρ k := sum_coe_sort S _
  have h := pred_ge_hoeffding (ι := S) (p := fun i : S => share I ρ i)
    (v := fun i : S => invShare I i) (fun i => (hb i).1) (fun i => (hb i).2.1)
    (fun i => (hb i).2.2) hfb hY ys (by rw [hcard]; exact hS.card_pos)
    (by rw [hsum, hcard]; exact hbar)
  rw [hsum, hcard] at h
  exact h

/-- The predictions depend on an instance only through the shares of the candidate models and
the weight of a fallback. -/
theorem nu_congr {I I' : Instance K T Y} {ρ : Ref} (ys : Y) (hk : ∀ k, hitK I' ρ k = hitK I ρ k)
    (hi : ∀ k, inv I' k = inv I k) (hb : benchAcc I' = benchAcc I)
    (e : Finset (Fin K) × ℕ) : nu I' ρ ys e = nu I ρ ys e := by
  unfold nu share invShare fbWeight
  simp only [hk, hi]
  cases ρ
  · simp only [hb]
  · rfl

/-- **Proposition 1(b)** (and its counterpart for the agreement in Appendix A.5). With `ê` and
`𝓢` as in part (a), there is another instance (that of Lemma A.1(b)) in which the errors of the
candidate models are nested and every model has the same share, the same share of invalid responses
and the same costs, and the benchmark model has the same accuracy and the same costs. In this
instance, no nontrivial ensemble attains more than `1 - u_min`, `ê` still has the highest
prediction among the candidates, and its overstatement is at least
`u_min - exp(-2|𝓢|(p̄_𝓢 - 1/2)²)`. -/
theorem curse_b (I : Instance K T Y) (ρ : Ref) (ys : Y) {A B : Y} (hAB : A ≠ B)
    (hY : 2 ≤ Fintype.card Y) (hT : 0 < T)
    (E' : Finset (Finset (Fin K) × ℕ)) (hE' : ∀ e ∈ E', IsEns e.1 e.2)
    {eh : Finset (Fin K) × ℕ} (heh : eh ∈ E')
    (hmax : ∀ e ∈ E', nu I ρ ys e ≤ nu I ρ ys eh) {S : Finset (Fin K)} (hS : S.Nonempty)
    (hSE : (S, S.card / 2 + 1) ∈ E') (hbar : 1 / 2 < meanShare I ρ S) :
    let I' := nested I ρ A B (fun _ => 0)
    (∀ k t, uK I' ρ k t ↔ t.val < W I ρ k) ∧ (∀ k t, uK I' ρ k t → I'.resp k t = some B) ∧
    (∀ k, share I' ρ k = share I ρ k) ∧ (∀ k, invShare I' k = invShare I k) ∧
    benchAcc I' = benchAcc I ∧ I'.cost = I.cost ∧ I'.cost₀ = I.cost₀ ∧
    (∀ S' n', IsEns S' n' → realized I' ρ (S', n') ≤ 1 - (Wmin I ρ : ℝ) / T) ∧
    (∀ e ∈ E', nu I' ρ ys e ≤ nu I' ρ ys eh) ∧
    (Wmin I ρ : ℝ) / T - Real.exp (-2 * S.card * (meanShare I ρ S - 1 / 2) ^ 2)
      ≤ nu I' ρ ys eh - realized I' ρ eh := by
  intro I'
  obtain ⟨-, hnest, hB, -, hinv, hhit, hbench, -, hc, hc₀, -⟩ := marginal_b I ρ hAB
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hnu : ∀ e, nu I' ρ ys e = nu I ρ ys e := nu_congr ys hhit hinv hbench
  have hreal : ∀ S' n', IsEns S' n' → realized I' ρ (S', n') ≤ 1 - (Wmin I ρ : ℝ) / T := by
    intro S' n' he
    obtain ⟨_, hn, hnS⟩ := he
    have h1 := hit_add_WE_le I' ρ hn
    have h2 : Wmin I ρ ≤ WE I' ρ S' n' := nested_WE_ge_Wmin I ρ hAB (S := S') (n := n') (by omega) hnS
    have : (hit I' ρ S' n' : ℝ) ≤ T - Wmin I ρ := by
      have : hit I' ρ S' n' + Wmin I ρ ≤ T := by omega
      have : (hit I' ρ S' n' : ℝ) + Wmin I ρ ≤ T := by exact_mod_cast this
      linarith
    show (hit I' ρ S' n' : ℝ) / T ≤ _
    rw [div_le_iff₀ hT', sub_mul, div_mul_cancel₀ _ hT'.ne', one_mul]
    exact this
  refine ⟨hnest, hB, fun k => by unfold share; rw [hhit k], fun k => by unfold invShare; rw [hinv k],
    hbench, hc, hc₀, hreal, fun e he => by rw [hnu, hnu]; exact hmax e he, ?_⟩
  have ha := curse_a I ρ ys hY hT E' hmax hS hSE hbar
  rw [← hnu eh] at ha
  have hr := hreal eh.1 eh.2 (hE' eh heh)
  linarith

/-! ## Example A.1 -/

/-- **Example A.1**, the given instance. Two candidate models with the cost `c` per query and a
benchmark model with the cost `c₀` per query that returns the correct answer on every query, so
that agreement and accuracy coincide. Each candidate model returns an answer other than `y_{0t}`
on `w` queries, the two sets of these queries are disjoint, and no candidate model returns an
invalid response. Then each candidate model agrees with the benchmark model on `T - w` queries,
the unanimity rule `({1, 2}, 2)` agrees on every query and falls back on `2w` queries, and its total
cost is `T(2c) + 2w c₀`. -/
theorem exampleMarginal (I : Instance 2 T Y) {w : ℕ} {c c₀ : ℝ}
    (hcorrect : ∀ t, I.bench t = some (I.label t)) (hvalid : ∀ k t, I.resp k t ≠ none)
    (hw : ∀ k, W I .bench k = w) (hdisj : ∀ t, ¬ (uK I .bench 0 t ∧ uK I .bench 1 t))
    (hc : ∀ k t, I.cost k t = c) (hc₀ : ∀ t, I.cost₀ t = c₀) :
    (∀ S n, hit I .correct S n = hit I .bench S n) ∧
    (∀ k, hit I .bench {k} 1 = T - w) ∧
    hit I .bench univ 2 = T ∧
    (univ.filter fun t => ∀ y, votes I univ t y < 2).card = 2 * w ∧
    ∑ t, (∑ k, I.cost k t + if (∀ y, votes I univ t y < 2) then I.cost₀ t else 0)
      = T * (2 * c) + 2 * w * c₀ := by
  have hu2 : (univ : Finset (Fin 2)).card < 2 * 2 := by simp
  -- the votes of the two models
  have hvotes : ∀ t y, votes I univ t y =
      (if I.resp 0 t = some y then 1 else 0) + (if I.resp 1 t = some y then 1 else 0) := by
    intro t y
    unfold votes
    rw [card_filter, Fin.sum_univ_two]
  -- a fallback happens exactly on the queries on which one of the models disagrees
  have hfb : ∀ t, (∀ y, votes I univ t y < 2) ↔ (uK I .bench 0 t ∨ uK I .bench 1 t) := by
    intro t
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hvalid 0 t)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hvalid 1 t)
    have hd := hdisj t
    unfold uK ref at hd ⊢
    rw [ha, hb] at hd ⊢
    simp only [hvotes, ha, hb, Option.some.injEq, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and] at hd ⊢
    constructor
    · intro h
      by_contra hn
      simp only [not_or, not_not] at hn
      have hba : b = a := Option.some_injective _ (hn.2.trans hn.1.symm)
      have := h a
      rw [if_pos rfl, if_pos hba] at this
      omega
    · intro h y
      by_cases hay : a = y <;> by_cases hby : b = y
      · exfalso; subst hay
        rcases h with h | h
        · exact hd ⟨h, by simpa [hby] using h⟩
        · exact hd ⟨by simpa [hby] using h, h⟩
      all_goals simp [hay, hby]
  refine ⟨fun S n => ?_, fun k => ?_, ?_, ?_, ?_⟩
  · unfold hit ref
    simp only [hcorrect]
  · have h1 := hit_add_WE_bench I (S := {k}) (n := 1) (by simp)
    rw [WE_singleton, hw k] at h1
    omega
  · have h1 := hit_add_WE_bench I hu2
    have h0 : WE I .bench univ 2 = 0 := by
      unfold WE
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro t - ⟨y, hy, hne⟩
      rw [hvotes] at hy
      have h0 : I.resp 0 t = some y := by by_contra h; simp [h] at hy; split_ifs at hy <;> omega
      have h1 : I.resp 1 t = some y := by by_contra h; simp [h] at hy; split_ifs at hy <;> omega
      exact hdisj t ⟨⟨by rw [h0]; simp, by rw [h0]; exact hne⟩,
        ⟨by rw [h1]; simp, by rw [h1]; exact hne⟩⟩
    omega
  · rw [filter_congr (fun t _ => hfb t), filter_or, card_union_of_disjoint]
    · unfold W at hw; rw [hw 0, hw 1]; ring
    · rw [disjoint_left]; intro t h0 h1
      exact hdisj t ⟨(mem_filter.mp h0).2, (mem_filter.mp h1).2⟩
  · have hcnt : (univ.filter fun t => ∀ y, votes I univ t y < 2).card = 2 * w := by
      rw [filter_congr (fun t _ => hfb t), filter_or, card_union_of_disjoint]
      · unfold W at hw; rw [hw 0, hw 1]; ring
      · rw [disjoint_left]; intro t h0 h1
        exact hdisj t ⟨(mem_filter.mp h0).2, (mem_filter.mp h1).2⟩
    simp only [Fin.sum_univ_two, hc, hc₀]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite, sum_const_zero,
      add_zero, sum_const, hcnt, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

omit [Fintype Y] in
/-- **Example A.1**, the cost of the sequential execution. A unanimity rule of two members whose
first member returns a valid label calls both members (Lemma 1 allows it to stop only once a label
has two votes or no label can reach two), so that the cost of its sequential execution is the cost
of calling both members, plus the benchmark model on a fallback, as in `exampleMarginal`. -/
theorem exampleMarginal_seqCost (ans : Fin 2 → Option Y) (h0 : ans 0 ≠ none) (cost : Fin 2 → ℝ)
    (c₀ : ℝ) : Voting.seqCost ans 2 cost c₀ = Voting.fullCost ans 2 cost c₀ := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp h0
  have hex : ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ 2 ∧ Voting.decided ans 2 ℓ :=
    ⟨2, by norm_num, le_rfl, Voting.VotingAux.decided_S ans⟩
  have hstop : Voting.stopIndex ans 2 = 2 := by
    unfold Voting.stopIndex
    rw [dif_pos hex, Nat.find_eq_iff]
    refine ⟨⟨by norm_num, le_rfl, Voting.VotingAux.decided_S ans⟩, ?_⟩
    intro ℓ hℓ hP
    obtain ⟨h1, -, hdec⟩ := hP
    have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    rcases hdec with ⟨y', hy'⟩ | hall
    · have := Voting.VotingAux.votes_le ans 1 y'
      omega
    · have h := hall y
      have hv : 1 ≤ Voting.votes ans 1 y := by
        rw [Voting.VotingAux.votes_eq_card, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
          ← Ne, ← nonempty_iff_ne_empty]
        exact ⟨0, Voting.VotingAux.mem_vset.mpr ⟨by norm_num, hy⟩⟩
      omega
  unfold Voting.seqCost Voting.fullCost Voting.seqOutcome Voting.fullOutcome
  rw [hstop]
  congr 1

omit [Fintype Y] in
/-- **Example A.1**, the cost comparison: the trivial ensemble costs
`T c₀ - (T(2c) + 2w c₀) = T[(1 - 2u)c₀ - 2c]` more than the unanimity rule, with `u = w/T`. -/
theorem exampleMarginal_cost {w : ℕ} {c c₀ : ℝ} (hT : 0 < T) :
    T * c₀ - (T * (2 * c) + 2 * w * c₀) = T * ((1 - 2 * ((w : ℝ) / T)) * c₀ - 2 * c) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

omit [Fintype Y] in
/-- **Example A.1**, the instance consistent with the individual models. In the instance of
Lemma A.1(b) for the response of the benchmark model, every candidate model has the same agreement,
the same share of invalid responses and the same costs, and every nontrivial ensemble agrees with
the benchmark model on only `T - w` queries. If `T - w < αT`, every nontrivial ensemble thus
misses the target `α` in an instance consistent with the agreements of the individual models. -/
theorem exampleMarginal_worst (I : Instance 2 T Y) {A B : Y} (hAB : A ≠ B) {w : ℕ}
    (hw : ∀ k, W I .bench k = w) :
    let I' := nested I .bench A B (fun _ => 0)
    (∀ k, hitK I' .bench k = hitK I .bench k) ∧ (∀ k, inv I' k = inv I k) ∧
    I'.cost = I.cost ∧ I'.cost₀ = I.cost₀ ∧
    ∀ S n, IsEns S n → hit I' .bench S n = T - w := by
  intro I'
  obtain ⟨-, -, -, -, hinv, hhit, -, -, hc, hc₀, -⟩ := marginal_b I .bench hAB
  refine ⟨hhit, hinv, hc, hc₀, fun S n he => ?_⟩
  obtain ⟨_, hn, hnS⟩ := he
  have h1 : hit I' .bench S n + WE I' .bench S n = T := hit_add_WE_bench I' hn
  have h2 : WE I' .bench S n = w :=
    nested_WE_const I .bench hAB (by omega) hnS (fun k _ => hw k)
  omega


end Curse

end CertifiedEnsembles
