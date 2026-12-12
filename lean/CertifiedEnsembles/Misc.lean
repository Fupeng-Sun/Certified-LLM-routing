import CertifiedEnsembles.FiniteModel
import CertifiedEnsembles.DiscModel
import CertifiedEnsembles.KL

/-!
# Smaller claims with an argument in the text

* Section 2: an agreement of at least `α` implies an accuracy of at least `p₀ + α - 1`.
* Proposition 1(a), the part argued by Jensen's inequality: under exchangeability with latent
  accuracy `Q`, `Pr(X_k = 1 ∀ k ∈ 𝓢) = E[Q^{|𝓢|}] ≥ p^{|𝓢|}`, strictly for `|𝓢| ≥ 2` unless `Q` is
  almost surely constant. The other parts of Proposition 1 are cited and not formalized.
* Appendix A.1: the supremum in the definition of the lookahead set is attained at an endpoint of
  the lookahead interval, and `a̲_j(â_j(e)) = a̲_j(e)`; the same for the discounted stream.
* Appendix B.1: `rad_H` is nondecreasing in `σ²` and `b` and nonincreasing in `m`.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace CertifiedEnsembles

/-- **Section 2.** Served answers `s`, benchmark answers `b` (`none` for an invalid response) and
correct labels `y` on `T` queries: if the served answers agree with the benchmark model on a share
of at least `α` of the queries and the benchmark model is correct on a share `p₀`, then the served
answers are correct on a share of at least `p₀ + α - 1`. -/
theorem accuracy_ge {Y : Type*} [DecidableEq Y] {T : ℕ} (s b : Fin T → Option Y) (y : Fin T → Y)
    {α : ℝ} (hα : α ≤ ((Finset.univ.filter (fun q => s q = b q)).card : ℝ) / T) :
    ((Finset.univ.filter (fun q => b q = some (y q))).card : ℝ) / T + α - 1
      ≤ ((Finset.univ.filter (fun q => s q = some (y q))).card : ℝ) / T := by
  set A := Finset.univ.filter (fun q => s q = b q)
  set B := Finset.univ.filter (fun q => b q = some (y q))
  set C := Finset.univ.filter (fun q => s q = some (y q))
  -- inclusion–exclusion: `|A| + |B| = |A ∪ B| + |A ∩ B| ≤ T + |C|` since `A ∩ B ⊆ C`
  have hsub : A ∩ B ⊆ C := by
    intro q hq
    simp only [A, B, C, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [hq.1, hq.2]
  have h1 : (A ∩ B).card ≤ C.card := Finset.card_le_card hsub
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : (A ∪ B).card ≤ T := by simpa only [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
  have key : (A.card : ℝ) + B.card ≤ C.card + T := by
    have : A.card + B.card ≤ C.card + T := by omega
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp only [Nat.cast_zero, div_zero] at hα ⊢
    linarith
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have e : (B.card : ℝ) / T + A.card / T - 1 = (A.card + B.card - T) / T := by
      field_simp
      ring
    have : ((A.card : ℝ) + B.card - T) / T ≤ C.card / T := by
      gcongr
      linarith
    linarith

/-- The law of `n` correctness indicators that are i.i.d. Bernoulli given a latent accuracy `Q`
with law `μ` (the representation of de Finetti's theorem). -/
noncomputable def mixLaw (μ : Measure ℝ) (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∫ q, bernLaw n q x ∂μ

namespace MiscAux

/-- `Σ_{x : x_k = 1} Π_j q^{x_j} (1 - q)^{1 - x_j} = q`. -/
theorem sum_bernLaw_filter (n : ℕ) (k : Fin n) (q : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x k = true), bernLaw n q x = q := by
  classical
  set g : Fin n → Bool → ℝ := fun j c =>
    if j = k then (if c then q else 0) else (if c then q else 1 - q) with hg
  have hterm : ∀ x : Fin n → Bool,
      (if x k = true then bernLaw n q x else 0) = ∏ j, g j (x j) := by
    intro x
    by_cases hx : x k = true
    · rw [if_pos hx]
      unfold bernLaw
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j = k
      · subst hj; simp only [hx, ↓reduceIte, hg]
      · simp only [hg, hj, ↓reduceIte]
    · rw [if_neg hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp only [hg, hx, ↓reduceIte, Bool.false_eq_true]
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun x _ => hterm x), ← Fintype.prod_sum]
  have hj : ∀ j, ∑ c : Bool, g j c = if j = k then q else 1 := by
    intro j
    by_cases hjk : j = k
    · simp only [Fintype.univ_bool, hg, hjk, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_insert,
        Finset.mem_singleton, Bool.true_eq_false, or_false]
    · simp only [Fintype.univ_bool, hg, hjk, ↓reduceIte, Finset.mem_singleton, Bool.true_eq_false,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Bool.false_eq_true,
        add_sub_cancel]
  simp only [hj, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- Concavity of `q ↦ √(q(1 - q))` on `[0, 1]`, from the Cauchy–Schwarz inequality. -/
theorem concaveOn_sqrt_mul_one_sub :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun q => Real.sqrt (q * (1 - q))) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  rw [Real.sqrt_mul hx0, Real.sqrt_mul hy0]
  have hp₁ := Real.sq_sqrt hx0
  have hq₁ := Real.sq_sqrt (sub_nonneg.2 hx1)
  have hp₂ := Real.sq_sqrt hy0
  have hq₂ := Real.sq_sqrt (sub_nonneg.2 hy1)
  set p₁ := Real.sqrt x
  set q₁ := Real.sqrt (1 - x)
  set p₂ := Real.sqrt y
  set q₂ := Real.sqrt (1 - y)
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have e1 : a * x + b * y = a * p₁ ^ 2 + b * p₂ ^ 2 := by rw [hp₁, hp₂]
  have e2 : 1 - (a * x + b * y) = a * q₁ ^ 2 + b * q₂ ^ 2 := by
    rw [hq₁, hq₂]
    linear_combination -hab
  rw [e2, e1]
  have key : (a * p₁ ^ 2 + b * p₂ ^ 2) * (a * q₁ ^ 2 + b * q₂ ^ 2)
      - (a * (p₁ * q₁) + b * (p₂ * q₂)) ^ 2 = a * b * (p₁ * q₂ - p₂ * q₁) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁ * q₂ - p₂ * q₁))]

/-- For `s, c ≥ 0`, the function `q ↦ q - s(√(c q(1 - q)) + k)` is convex on `[0, 1]`. -/
theorem convexOn_sub_mul_sqrt {s c k : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun q : ℝ => q - s * (Real.sqrt (c * (q * (1 - q))) + k)) := by
  have hA : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun q : ℝ => q) := convexOn_id (convex_Icc 0 1)
  have hB : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (-(fun q : ℝ => (s * Real.sqrt c) • Real.sqrt (q * (1 - q)))) :=
    (concaveOn_sqrt_mul_one_sub.smul (mul_nonneg hs (Real.sqrt_nonneg c))).neg
  have hC : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => -(s * k)) :=
    convexOn_const _ (convex_Icc 0 1)
  have := (hA.add hB).add hC
  convert this using 1
  funext q
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  rw [Real.sqrt_mul hc]
  ring

/-- A convex function on `[0, 1]` attains its supremum over `[lo, hi] ⊆ [0, 1]` at an endpoint. -/
theorem sSup_image_eq_max {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {lo hi : ℝ}
    (h0 : 0 ≤ lo) (hlh : lo ≤ hi) (h1 : hi ≤ 1) :
    sSup (f '' Set.Icc lo hi) = max (f lo) (f hi) := by
  have hlo : lo ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, hlh.trans h1⟩
  have hhi : hi ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hlh, h1⟩
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total (f lo) (f hi) with h | h
    · rw [max_eq_right h]; exact ⟨hi, ⟨hlh, le_rfl⟩, rfl⟩
    · rw [max_eq_left h]; exact ⟨lo, ⟨le_rfl, hlh⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    apply hf.le_on_segment hlo hhi
    rw [segment_eq_Icc hlh]
    exact hq

/-- `ρ(m, N) ≥ 0` also for `m = 0`. -/
theorem rho_nonneg_of_le {m N : ℕ} (hmN : m ≤ N) : 0 ≤ rho m N := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    unfold rho
    simp only [mul_zero, zero_le, if_true, Nat.cast_zero, zero_sub]
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    rw [neg_div]
    linarith
  · exact rho_nonneg h hmN

end MiscAux

/-- **Proposition 1(a)**, first claim: `Pr(X_k = 1 ∀ k) = E[Q^n]`, `Pr(X_k = 1) = E[Q] = p` and
`E[Q^n] ≥ p^n`, with strict inequality for `n ≥ 2` unless `Q` is almost surely constant. -/
theorem prop1a {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (n : ℕ) (k : Fin n) :
    mixLaw μ n (fun _ => true) = ∫ q, q ^ n ∂μ ∧
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x k = true), mixLaw μ n x = ∫ q, q ∂μ ∧
    (∫ q, q ∂μ) ^ n ≤ ∫ q, q ^ n ∂μ ∧
    (2 ≤ n → ¬ (∀ᵐ q ∂μ, q = ∫ q, q ∂μ) → (∫ q, q ∂μ) ^ n < ∫ q, q ^ n ∂μ) := by
  have hae01 : ∀ᵐ q ∂μ, q ∈ Set.Icc (0 : ℝ) 1 := ae_iff.2 hμ
  have hae : ∀ᵐ q ∂μ, q ∈ Set.Ici (0 : ℝ) := hae01.mono (fun q hq => hq.1)
  have hrestr : μ.restrict (Set.Icc (0 : ℝ) 1) = μ := Measure.restrict_eq_self_of_ae_mem hae01
  -- continuous functions are integrable, since `μ` lives on `[0, 1]`
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable g μ := by
    intro g hg
    have := hg.integrableOn_Icc (μ := μ) (a := 0) (b := 1)
    rwa [IntegrableOn, hrestr] at this
  have hint_id : Integrable (fun q : ℝ => q) μ := hint _ continuous_id
  have hint_pow : Integrable (fun q : ℝ => q ^ n) μ := hint _ (continuous_pow n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mixLaw, bernLaw, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hcont : ∀ x : Fin n → Bool, Continuous (fun q => bernLaw n q x) := by
      intro x
      unfold bernLaw
      refine continuous_finsetProd _ (fun j _ => ?_)
      by_cases hj : x j = true
      · simp only [hj, if_true]
        exact continuous_id
      · have e : (fun q : ℝ => if x j = true then q else 1 - q) = fun q => 1 - q := by
          funext q
          simp only [hj, Bool.false_eq_true, ↓reduceIte]
        rw [e]
        fun_prop
    unfold mixLaw
    rw [← integral_finsetSum _ (fun x _ => hint _ (hcont x))]
    simp only [MiscAux.sum_bernLaw_filter]
  · exact (convexOn_pow n).map_integral_le (continuousOn_pow n) isClosed_Ici hae hint_id hint_pow
  · intro hn hne
    rcases (strictConvexOn_pow hn).ae_eq_const_or_map_average_lt (continuousOn_pow n) isClosed_Ici
        hae hint_id hint_pow with h | h
    · exfalso
      apply hne
      rw [average_eq_integral] at h
      exact h
    · simpa only [average_eq_integral] using h

namespace FiniteModel

variable {E : Type*} [Fintype E] [DecidableEq E] {M : FiniteModel E}

-- The section variables `[Fintype E] [DecidableEq E]` are part of the statements below.
set_option linter.unusedSectionVars false

/-- **Appendix A.1.** `a̲_j(â_j(e)) = a̲_j(e)` for `e ≠ 0`. -/
theorem aLowQ_aHat (j : ℕ) {e : E} (he : e ≠ M.triv) : M.aLowQ j (M.aHat j e) = M.aLow j e := by
  simp only [aLowQ, aLow, if_neg he, radA, varA]

namespace MiscAux

/-- The checkpoints are nondecreasing up to `R`. -/
theorem m_mono (hv : M.Valid) {i j : ℕ} (hij : i ≤ j) (hjR : j ≤ M.R) : M.m i ≤ M.m j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (hv.m_lt k (by omega)).le

theorem m_lt_T (hv : M.Valid) {j : ℕ} (hjR : j ≤ M.R) : M.m j < M.T :=
  lt_of_le_of_lt (m_mono hv hjR le_rfl) hv.m_R_lt

end MiscAux

/-- **Appendix A.1.** The function `q ↦ q - T/(T - m_j) rad(q(1-q), 1; m_j, T)` is convex on
`[0, 1]`, so that the supremum of `a̲_j` over an interval in `[0, 1]` is attained at an endpoint. -/
theorem convex_aLowQ (hv : M.Valid) {j : ℕ} (hjR : j ≤ M.R) :
    ConvexOn ℝ (Set.Icc 0 1)
      (fun q : ℝ => q - M.scale j * rad M.D (q * (1 - q)) 1 (M.m j) M.T) := by
  have hmT : (M.m j : ℝ) < M.T := by exact_mod_cast MiscAux.m_lt_T hv hjR
  have hs : 0 ≤ M.scale j := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc : 0 ≤ 2 * rho (M.m j) M.T * M.D / M.m j :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (MiscAux.rho_nonneg_of_le (MiscAux.m_lt_T hv hjR).le)) hv.D_nonneg) (Nat.cast_nonneg _)
  have := MiscAux.convexOn_sub_mul_sqrt (k := kappa * 1 * M.D / M.m j) hs hc
  convert this using 1
  funext q
  unfold rad
  congr 4
  ring

theorem sSup_aLowQ (hv : M.Valid) {j : ℕ} (hjR : j ≤ M.R) {lo hi : ℝ} (h0 : 0 ≤ lo)
    (hlh : lo ≤ hi) (h1 : hi ≤ 1) :
    sSup (M.aLowQ j '' Set.Icc lo hi) = max (M.aLowQ j lo) (M.aLowQ j hi) := by
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (M.aLowQ j) := by
    have := (convex_aLowQ hv hjR).sup (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
    convert this using 1
  exact MiscAux.sSup_image_eq_max hconv h0 hlh h1

end FiniteModel

namespace DiscModel

variable {E : Type*} [Fintype E] [DecidableEq E] {M : DiscModel E}

-- The section variables `[Fintype E] [DecidableEq E]` are part of the statements below.
set_option linter.unusedSectionVars false

theorem aLowQ_aHat (j : ℕ) {e : E} (he : e ≠ M.triv) : M.aLowQ j (M.aHat j e) = M.aLow j e := by
  simp only [aLowQ, aLow, if_neg he, radA, varA]

theorem sSup_aLowQ (hv : M.Valid) (j : ℕ) {lo hi : ℝ} (h0 : 0 ≤ lo) (hlh : lo ≤ hi)
    (h1 : hi ≤ 1) :
    sSup (M.aLowQ j '' Set.Icc lo hi) = max (M.aLowQ j lo) (M.aLowQ j hi) := by
  have hc : 0 ≤ 2 * M.D / (M.m j : ℝ) :=
    div_nonneg (mul_nonneg zero_le_two hv.D_nonneg) (Nat.cast_nonneg _)
  have h₀ := MiscAux.convexOn_sub_mul_sqrt (s := 1) (k := 3 * 1 * M.D / M.m j) zero_le_one hc
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (M.aLowQ j) := by
    have := h₀.sup (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
    convert this using 1
    funext q
    simp only [aLowQ, radH, Pi.sup_apply, one_mul]
    congr 4
    ring
  exact MiscAux.sSup_image_eq_max hconv h0 hlh h1

end DiscModel

/-- **Appendix B.1.** `rad_H` is nondecreasing in `σ²` and `b` and nonincreasing in `m`. -/
theorem radH_mono {D : ℝ} (hD : 0 ≤ D) {s₁ s₂ b₁ b₂ : ℝ} (hs : s₁ ≤ s₂) (hb : b₁ ≤ b₂)
    {m : ℕ} : radH D s₁ b₁ m ≤ radH D s₂ b₂ m := by
  unfold radH
  gcongr

theorem radH_antitone_m {D σsq b : ℝ} (hD : 0 ≤ D) (hσ : 0 ≤ σsq) (hb : 0 ≤ b) {m m' : ℕ}
    (hm : 1 ≤ m) (h : m ≤ m') : radH D σsq b m' ≤ radH D σsq b m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmm' : (m : ℝ) ≤ m' := by exact_mod_cast h
  have h1 : 0 ≤ 2 * σsq * D := by positivity
  have h2 : 0 ≤ 3 * b * D := by positivity
  unfold radH
  gcongr

end CertifiedEnsembles
