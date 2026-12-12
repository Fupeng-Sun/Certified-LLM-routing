import CertifiedEnsembles.Sampling

/-!
# Relative entropy of finite distributions

The binary relative entropy `kl(p, q)`, the relative entropy and the total variation distance of
distributions on a finite set, and the facts used in the proofs of the lower bounds: the bound
`kl(p, q) ≤ (p - q)²/(q(1 - q))`, the bound `kl(p, q) ≥ p log(1/q) - log 2`, Pinsker's inequality, the
data-processing inequality for a randomized test, and the chain rule for draws without replacement
(Lemma A.5(4)) and for independent draws (Lemma B.4).

`Real.log` satisfies `log 0 = 0`, so that `0 · log(0/q) = 0` as in the usual convention.
-/

open Real Finset

namespace CertifiedEnsembles

/-- The Bernoulli relative entropy `kl(p, q) = p log(p/q) + (1-p) log((1-p)/(1-q))`. -/
noncomputable def klB (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The relative entropy of two distributions on a finite set. -/
noncomputable def KLf {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ a, P a * Real.log (P a / Q a)

/-- The total variation distance of two distributions on a finite set. -/
noncomputable def TVf {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  ∑ a, max (P a - Q a) 0

namespace KLAux

/-- `p log(p/q) = p log p - p log q` for `q ≠ 0`, also for `p = 0`. -/
theorem mul_log_div_eq (p q : ℝ) (hq : q ≠ 0) :
    p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Real.log_div hp hq]; ring

/-- `x log(x/y) ≤ x (x/y - 1)` for `x ≥ 0` and `y > 0`, from `log z ≤ z - 1`. -/
theorem mul_log_div_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) ≤ x * (x / y - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx' hy)) hx

/-- `kl(p, q) = -h(p) - p log q - (1-p) log(1-q)` with the binary entropy `h`. -/
theorem klB_eq_binEntropy (p q : ℝ) (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    klB p q = -Real.binEntropy p - p * Real.log q - (1 - p) * Real.log (1 - q) := by
  unfold klB Real.binEntropy
  rw [mul_log_div_eq p q hq0, mul_log_div_eq (1 - p) (1 - q) hq1, Real.log_inv, Real.log_inv]
  ring

theorem continuousOn_const_mul_log {c : ℝ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f s)
    (h : c = 0 ∨ ∀ x ∈ s, f x ≠ 0) : ContinuousOn (fun x => c * Real.log (f x)) s := by
  rcases h with rfl | h
  · simp only [zero_mul]; exact continuousOn_const
  · exact continuousOn_const.mul (hf.log h)

/-- The auxiliary function `G(x) = -p log x - (1-p) log(1-x) - 2(p-x)²` of the proof of Pinsker's
inequality, so that `kl(p, q) - 2(p - q)² = G(q) - G(p)`. -/
noncomputable def pinskerG (p x : ℝ) : ℝ :=
  -(p * Real.log x) - (1 - p) * Real.log (1 - x) - 2 * (p - x) ^ 2

/-- `G'(x) = (x - p)(1/(x(1-x)) - 4) = (x - p)(1 - 2x)²/(x(1-x))`. -/
theorem hasDerivAt_pinskerG (p : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (pinskerG p) ((x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
  have h1 : HasDerivAt (fun x => Real.log x) x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - x)) x := by
    have := ((hasDerivAt_id x).const_sub 1).log (by simp; linarith)
    simpa using this
  have h3 : HasDerivAt (fun x => (p - x) ^ 2) (2 * (p - x) * (-1)) x := by
    have := ((hasDerivAt_id x).const_sub p).pow 2
    simpa using this
  have := ((h1.const_mul p).neg.sub (h2.const_mul (1 - p))).sub (h3.const_mul 2)
  convert this using 1
  have hx1' : 1 - x ≠ 0 := by linarith
  field_simp
  ring

/-- `G` decreases on `[q, p]` and increases on `[p, q]`, so that `G(p) ≤ G(q)`. -/
theorem pinskerG_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    pinskerG p p ≤ pinskerG p q := by
  rcases le_total p q with hpq | hqp
  · have hcont : ContinuousOn (pinskerG p) (Set.Icc p q) := by
      unfold pinskerG
      refine ((continuousOn_const_mul_log continuousOn_id ?_).neg.sub
        (continuousOn_const_mul_log (continuousOn_const.sub continuousOn_id) ?_)).sub
        (by fun_prop)
      · rcases eq_or_lt_of_le hp0 with h | h
        · exact Or.inl h.symm
        · exact Or.inr fun x hx => by simp only [id]; linarith [hx.1]
      · exact Or.inr fun x hx => by simp only [id]; linarith [hx.2]
    have hmono : MonotoneOn (pinskerG p) (Set.Icc p q) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q) hcont
        (f' := fun x => (x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x)))
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hasDerivAt_pinskerG p (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        exact div_nonneg (mul_nonneg (by linarith [hx.1]) (sq_nonneg _))
          (mul_pos hx0 hx1).le
    exact hmono (Set.left_mem_Icc.2 hpq) (Set.right_mem_Icc.2 hpq) hpq
  · have hcont : ContinuousOn (pinskerG p) (Set.Icc q p) := by
      unfold pinskerG
      refine ((continuousOn_const_mul_log continuousOn_id ?_).neg.sub
        (continuousOn_const_mul_log (continuousOn_const.sub continuousOn_id) ?_)).sub
        (by fun_prop)
      · exact Or.inr fun x hx => by simp only [id]; linarith [hx.1]
      · rcases eq_or_lt_of_le hp1 with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr fun x hx => by simp only [id]; linarith [hx.2]
    have hanti : AntitoneOn (pinskerG p) (Set.Icc q p) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc q p) hcont
        (f' := fun x => (x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x)))
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hasDerivAt_pinskerG p (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (sq_nonneg _))
          (mul_pos hx0 hx1).le
    exact hanti (Set.left_mem_Icc.2 hqp) (Set.right_mem_Icc.2 hqp) hqp

end KLAux

/-- The elementary bound `kl(p, q) ≤ (p - q)²/(q(1 - q))`, from `log x ≤ x - 1`. -/
theorem klB_le_chi2 {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    klB p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have h1 := KLAux.mul_log_div_le p q hp0 hq0
  have h2 := KLAux.mul_log_div_le (1 - p) (1 - q) (by linarith) (by linarith)
  have hq1' : (1 - q) ≠ 0 := by linarith
  calc klB p q ≤ p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) := add_le_add h1 h2
    _ = (p - q) ^ 2 / (q * (1 - q)) := by
      field_simp
      ring

/-- `kl(p, q) ≥ p log(1/q) - log 2`, since the binary entropy is at most `log 2`. -/
theorem klB_ge {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (1 / q) - Real.log 2 ≤ klB p q := by
  -- the hypothesis `0 ≤ p` is not needed
  have _ := hp0
  rw [KLAux.klB_eq_binEntropy p q hq0.ne' (by linarith)]
  have h1 := Real.binEntropy_le_log_two (p := p)
  have h2 : Real.log (1 - q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h3 : (1 - p) * Real.log (1 - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
  rw [one_div, Real.log_inv]
  linarith

/-- Pinsker's inequality for Bernoulli distributions: `kl(p, q) ≥ 2 (p - q)²`. -/
theorem klB_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ klB p q := by
  have h := KLAux.pinskerG_le hp0 hp1 hq0 hq1
  have e : klB p q - 2 * (p - q) ^ 2 = KLAux.pinskerG p q - KLAux.pinskerG p p := by
    unfold klB KLAux.pinskerG
    rw [KLAux.mul_log_div_eq p q hq0.ne', KLAux.mul_log_div_eq (1 - p) (1 - q) (by linarith)]
    ring
  linarith

variable {α : Type*} [Fintype α]

namespace KLAux

/-- The log-sum inequality with weights `w ≥ 0`:
`(Σ P w) log(Σ P w / Σ Q w) ≤ Σ P w log(P/Q)`. -/
theorem log_sum_le (P Q w : α → ℝ) (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 < Q a)
    (hw : ∀ a, 0 ≤ w a) :
    (∑ a, P a * w a) * Real.log ((∑ a, P a * w a) / (∑ a, Q a * w a))
      ≤ ∑ a, P a * w a * Real.log (P a / Q a) := by
  set A := ∑ a, P a * w a with hA
  set B := ∑ a, Q a * w a with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => mul_nonneg (hP a) (hw a)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => mul_nonneg (hQ a).le (hw a)
  -- termwise, by `log z ≤ z - 1` with `z = (A/B)/(P a/Q a)`
  have key : ∀ a, P a * w a * Real.log (A / B) - P a * w a * Real.log (P a / Q a)
      ≤ A * (Q a * w a) / B - P a * w a := by
    intro a
    rcases eq_or_lt_of_le (mul_nonneg (hP a) (hw a)) with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, sub_zero, sub_self]
      exact div_nonneg (mul_nonneg hA0 (mul_nonneg (hQ a).le (hw a))) hB0
    · have hPa : 0 < P a := by
        rcases eq_or_lt_of_le (hP a) with h | h
        · rw [← h] at hpos; simp at hpos
        · exact h
      have hwa : 0 < w a := by
        rcases eq_or_lt_of_le (hw a) with h | h
        · rw [← h] at hpos; simp at hpos
        · exact h
      have hAp : 0 < A := lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun a => P a * w a)
          (fun b _ => mul_nonneg (hP b) (hw b)) (Finset.mem_univ a))
      have hBp : 0 < B := lt_of_lt_of_le (mul_pos (hQ a) hwa)
        (Finset.single_le_sum (f := fun a => Q a * w a)
          (fun b _ => mul_nonneg (hQ b).le (hw b)) (Finset.mem_univ a))
      have hlog : Real.log (A / B) - Real.log (P a / Q a)
          ≤ (A / B) / (P a / Q a) - 1 := by
        rw [← Real.log_div (div_pos hAp hBp).ne' (div_pos hPa (hQ a)).ne']
        exact Real.log_le_sub_one_of_pos (div_pos (div_pos hAp hBp) (div_pos hPa (hQ a)))
      have := mul_le_mul_of_nonneg_left hlog hpos.le
      have e : P a * w a * ((A / B) / (P a / Q a) - 1) = A * (Q a * w a) / B - P a * w a := by
        field_simp
      nlinarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.mul_sum] at hsum
  have hfin : A * B / B - A ≤ 0 := by
    rcases eq_or_ne B 0 with h | h
    · rw [h]; simp [hA0]
    · rw [mul_div_assoc, div_self h]; simp
  linarith

end KLAux

/-- The data-processing inequality for a randomized test `φ` with values in `[0, 1]`:
`KL(P ‖ Q) ≥ kl(Σ P φ, Σ Q φ)`. -/
theorem klB_le_KLf (P Q φ : α → ℝ) (hP : ∀ a, 0 ≤ P a) (hPs : ∑ a, P a = 1)
    (hQ : ∀ a, 0 < Q a) (hQs : ∑ a, Q a = 1) (hφ : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) :
    klB (∑ a, P a * φ a) (∑ a, Q a * φ a) ≤ KLf P Q := by
  -- the log-sum inequality on the events `{test accepts}` and `{test rejects}`
  have h1 := KLAux.log_sum_le P Q φ hP hQ fun a => (hφ a).1
  have h2 := KLAux.log_sum_le P Q (fun a => 1 - φ a) hP hQ fun a => by linarith [(hφ a).2]
  have e1 : ∑ a, P a * (1 - φ a) = 1 - ∑ a, P a * φ a := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hPs]
  have e2 : ∑ a, Q a * (1 - φ a) = 1 - ∑ a, Q a * φ a := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hQs]
  rw [e1, e2] at h2
  have e3 : KLf P Q = ∑ a, P a * φ a * Real.log (P a / Q a)
      + ∑ a, P a * (1 - φ a) * Real.log (P a / Q a) := by
    unfold KLf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  unfold klB
  linarith

/-- A test cannot separate two distributions by more than their total variation distance. -/
theorem test_le_add_TVf (P Q φ : α → ℝ) (hφ : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) :
    ∑ a, P a * φ a ≤ ∑ a, Q a * φ a + TVf P Q := by
  unfold TVf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : (P a - Q a) * φ a ≤ max (P a - Q a) 0 * φ a :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hφ a).1
  have h2 : max (P a - Q a) 0 * φ a ≤ max (P a - Q a) 0 :=
    mul_le_of_le_one_right (le_max_right _ _) (hφ a).2
  nlinarith

/-- Pinsker's inequality: `TV(P, Q) ≤ √(KL(P ‖ Q)/2)`. -/
theorem TVf_le_sqrt_KLf (P Q : α → ℝ) (hP : ∀ a, 0 ≤ P a) (hPs : ∑ a, P a = 1)
    (hQ : ∀ a, 0 < Q a) (hQs : ∑ a, Q a = 1) : TVf P Q ≤ Real.sqrt (KLf P Q / 2) := by
  classical
  -- the test `φ = 1{P > Q}` attains the total variation distance
  set φ : α → ℝ := fun a => if Q a < P a then 1 else 0 with hφdef
  have hφ : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1 := fun a => by
    simp only [hφdef]; split_ifs <;> norm_num
  have hTV : TVf P Q = ∑ a, P a * φ a - ∑ a, Q a * φ a := by
    unfold TVf
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hφdef]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  by_cases hex : ∃ a, Q a < P a
  · obtain ⟨a, ha⟩ := hex
    have hq0 : 0 < ∑ a, Q a * φ a := by
      have h1 : Q a * φ a ≤ ∑ b, Q b * φ b :=
        Finset.single_le_sum (f := fun b => Q b * φ b)
          (fun b _ => mul_nonneg (hQ b).le (hφ b).1) (Finset.mem_univ a)
      have h2 : Q a * φ a = Q a := by simp [hφdef, ha]
      linarith [hQ a]
    -- since `Σ P = Σ Q`, the test does not accept everywhere
    have hex2 : ∃ b, P b ≤ Q b := by
      by_contra hcon
      simp only [not_exists, not_le] at hcon
      have : ∑ b, Q b < ∑ b, P b :=
        Finset.sum_lt_sum_of_nonempty ⟨a, Finset.mem_univ a⟩ fun b _ => hcon b
      linarith
    obtain ⟨b, hb⟩ := hex2
    have hq1 : ∑ a, Q a * φ a < 1 := by
      have e : ∑ a, Q a * φ a + ∑ a, Q a * (1 - φ a) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ a, (Q a * φ a + Q a * (1 - φ a)) = ∑ a, Q a :=
              Finset.sum_congr rfl fun a _ => by ring
          _ = 1 := hQs
      have h1 : Q b * (1 - φ b) ≤ ∑ c, Q c * (1 - φ c) :=
        Finset.single_le_sum (f := fun c => Q c * (1 - φ c))
          (fun c _ => mul_nonneg (hQ c).le (by linarith [(hφ c).2])) (Finset.mem_univ b)
      have h2 : Q b * (1 - φ b) = Q b := by
        simp [hφdef, not_lt.2 hb]
      linarith [hQ b]
    have hp0 : 0 ≤ ∑ a, P a * φ a := Finset.sum_nonneg fun a _ => mul_nonneg (hP a) (hφ a).1
    have hp1 : ∑ a, P a * φ a ≤ 1 := by
      rw [← hPs]
      exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hP a) (hφ a).2
    have hpin := klB_pinsker hp0 hp1 hq0 hq1
    have hdp := klB_le_KLf P Q φ hP hPs hQ hQs hφ
    have hTV0 : 0 ≤ TVf P Q := Finset.sum_nonneg fun a _ => le_max_right _ _
    rw [Real.le_sqrt hTV0 (by nlinarith), hTV]
    linarith
  · -- `P ≤ Q` everywhere, so that the total variation distance is zero
    have hφ0 : ∀ a, φ a = 0 := fun a => by
      simp only [hφdef]
      rw [if_neg]
      exact fun h => hex ⟨a, h⟩
    rw [hTV]
    simp only [hφ0, mul_zero, Finset.sum_const_zero, sub_zero]
    exact Real.sqrt_nonneg _

/-- Extension of a finite word to a sequence. -/
def extWord {m : ℕ} (w : Fin m → Bool) : ℕ → Bool := fun k => if h : k < m then w ⟨k, h⟩ else false

/-- The law of the first `m` draws without replacement, as a function on words of length `m`. -/
noncomputable def urnLaw (m N T : ℕ) (w : Fin m → Bool) : ℝ := urnProb m N T (extWord w)

namespace KLAux

/-- A sum over the words of length `m + 1`, split by the first letter. -/
theorem sum_words_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ w, f w = ∑ b : Bool, ∑ w : Fin m → Bool, f (Fin.cons b w) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The chain rule for the relative entropy of two laws of words of length `m + 1`, which are
products of the laws `πp`, `πq` of the first letter and the conditional laws `P' b`, `Q' b` of the
remaining letters given the first letter `b`:
`KL(P ‖ Q) = Σ_b πp(b) log(πp(b)/πq(b)) + Σ_b πp(b) KL(P' b ‖ Q' b)`. -/
theorem KLf_words_succ {m : ℕ} (P Q : (Fin (m + 1) → Bool) → ℝ) (πp πq : Bool → ℝ)
    (P' Q' : Bool → (Fin m → Bool) → ℝ)
    (hP : ∀ b w, P (Fin.cons b w) = πp b * P' b w)
    (hQ : ∀ b w, Q (Fin.cons b w) = πq b * Q' b w)
    (hπq : ∀ b, πq b ≠ 0) (hQ' : ∀ b w, Q' b w ≠ 0)
    (hsum : ∀ b, πp b ≠ 0 → ∑ w, P' b w = 1) :
    KLf P Q = ∑ b, πp b * Real.log (πp b / πq b) + ∑ b, πp b * KLf (P' b) (Q' b) := by
  unfold KLf
  rw [sum_words_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [hP, hQ]
  rcases eq_or_ne (πp b) 0 with h0 | h0
  · simp [h0]
  · have e : ∀ w, πp b * P' b w * Real.log (πp b * P' b w / (πq b * Q' b w))
        = πp b * Real.log (πp b / πq b) * P' b w
          + πp b * (P' b w * Real.log (P' b w / Q' b w)) := by
      intro w
      rcases eq_or_ne (P' b w) 0 with h1 | h1
      · simp [h1]
      · rw [mul_div_mul_comm, Real.log_mul (div_ne_zero h0 (hπq b)) (div_ne_zero h1 (hQ' b w))]
        ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum b h0, mul_one]

theorem extWord_cons_zero {m : ℕ} (b : Bool) (w : Fin m → Bool) :
    extWord (Fin.cons b w : Fin (m + 1) → Bool) 0 = b := by
  simp [extWord]

theorem extWord_cons_succ {m : ℕ} (b : Bool) (w : Fin m → Bool) :
    (fun k => extWord (Fin.cons b w : Fin (m + 1) → Bool) (k + 1)) = extWord w := by
  funext k
  unfold extWord
  by_cases hk : k < m
  · rw [dif_pos (by omega), dif_pos hk]
    exact Fin.cons_succ (α := fun _ => Bool) b w ⟨k, hk⟩
  · rw [dif_neg (by omega), dif_neg hk]

/-- The recursion of `urnProb` on the first draw, for words. -/
theorem urnLaw_cons (m N T : ℕ) (b : Bool) (w : Fin m → Bool) :
    urnLaw (m + 1) N T (Fin.cons b w)
      = (if b then (N : ℝ) / T else ((T : ℝ) - N) / T)
        * urnLaw m (if b then N - 1 else N) (T - 1) w := by
  unfold urnLaw
  rw [urnProb, extWord_cons_zero, extWord_cons_succ]

theorem urnProb_nonneg_aux : ∀ (m N T : ℕ) (w : ℕ → Bool), N ≤ T → 0 ≤ urnProb m N T w
  | 0, N, T, w, _ => by simp [urnProb]
  | m + 1, N, T, w, h => by
    rw [urnProb]
    cases hw : w 0
    · simp only [Bool.false_eq_true, if_false]
      rcases Nat.lt_or_ge N T with hlt | hge
      · refine mul_nonneg (div_nonneg ?_ (Nat.cast_nonneg _))
          (urnProb_nonneg_aux m N (T - 1) _ (by omega))
        have : (N : ℝ) ≤ T := by exact_mod_cast h
        linarith
      · -- `N = T`: the first factor vanishes
        have : N = T := le_antisymm h hge
        subst this
        simp
    · simp only [if_true]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (urnProb_nonneg_aux m (N - 1) (T - 1) _ (by omega))

theorem urnLaw_sum_aux : ∀ (m N T : ℕ), m ≤ T → N ≤ T → ∑ w, urnLaw m N T w = 1
  | 0, N, T, _, _ => by simp [urnLaw, urnProb]
  | m + 1, N, T, hm, hN => by
    rw [sum_words_succ, Fintype.sum_bool]
    simp only [urnLaw_cons, if_true, Bool.false_eq_true, if_false]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      urnLaw_sum_aux m (N - 1) (T - 1) (by omega) (by omega)]
    have hT : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    rcases Nat.lt_or_ge N T with hlt | hge
    · rw [urnLaw_sum_aux m N (T - 1) (by omega) (by omega)]
      field_simp
      ring
    · -- `N = T`: the second branch has probability zero
      have : N = T := le_antisymm hN hge
      subst this
      field_simp
      ring

/-- The conditional success probability after a true first draw. -/
theorem ratio_shift_true {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (s v : ℕ) :
    (((N - 1 : ℕ) : ℝ) - v) / (((T - 1 : ℕ) : ℝ) - s)
      = ((N : ℝ) - (v + 1 : ℕ)) / ((T : ℝ) - (s + 1 : ℕ)) := by
  push_cast [Nat.cast_sub hN, Nat.cast_sub hT]
  ring_nf

/-- The conditional success probability after a false first draw. -/
theorem ratio_shift_false {N T : ℕ} (hT : 1 ≤ T) (s v : ℕ) :
    ((N : ℝ) - v) / (((T - 1 : ℕ) : ℝ) - s)
      = ((N : ℝ) - v) / ((T : ℝ) - (s + 1 : ℕ)) := by
  push_cast [Nat.cast_sub hT]
  ring_nf

theorem urnProb_pos_aux : ∀ (m N T : ℕ),
    (∀ s < m, ∀ v ≤ s,
      0 < ((N : ℝ) - v) / ((T : ℝ) - s) ∧ ((N : ℝ) - v) / ((T : ℝ) - s) < 1) →
    ∀ w : ℕ → Bool, 0 < urnProb m N T w
  | 0, _, _, _, _ => by simp [urnProb]
  | m + 1, N, T, h, w => by
    have h00 := h 0 (by omega) 0 le_rfl
    simp only [Nat.cast_zero, sub_zero] at h00
    have hT : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h' | h'
      · rw [h'] at h00; simp at h00
      · exact h'
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have hN0 : (0 : ℝ) < N := by
      have := h00.1
      rwa [div_pos_iff_of_pos_right hTr] at this
    have hNT : (N : ℝ) < T := by
      have := h00.2
      rwa [div_lt_one hTr] at this
    have hN1 : 1 ≤ N := by exact_mod_cast hN0
    rw [urnProb]
    cases hw : w 0
    · simp only [Bool.false_eq_true, if_false]
      refine mul_pos (div_pos (by linarith) hTr) (urnProb_pos_aux m N (T - 1) ?_ _)
      intro s hs v hv
      rw [ratio_shift_false hT s v]
      exact h (s + 1) (by omega) v (by omega)
    · simp only [if_true]
      refine mul_pos (div_pos hN0 hTr) (urnProb_pos_aux m (N - 1) (T - 1) ?_ _)
      intro s hs v hv
      rw [ratio_shift_true hN1 hT s v]
      exact h (s + 1) (by omega) (v + 1) (by omega)

theorem urnLaw_prob_aux {m N T : ℕ} (hmT : m ≤ T) (hN : N ≤ T) :
    (∀ w, 0 ≤ urnLaw m N T w) ∧ ∑ w, urnLaw m N T w = 1 :=
  ⟨fun _ => urnProb_nonneg_aux m N T _ hN, urnLaw_sum_aux m N T hmT hN⟩

theorem urnLaw_pos_aux {m N T : ℕ}
    (hpos : ∀ s < m, ∀ v ≤ s,
      0 < ((N : ℝ) - v) / ((T : ℝ) - s) ∧ ((N : ℝ) - v) / ((T : ℝ) - s) < 1)
    (w : Fin m → Bool) : 0 < urnLaw m N T w :=
  urnProb_pos_aux m N T hpos _

end KLAux

/-- **Lemma A.5(4)** (chain rule). Draws without replacement from urns with `Np ≥ Nm` true balls
among `T`: if every conditional success probability `p_s^± = (N_± - v)/(T - s)` with `s < m` and
`v ≤ s` lies in `[a, b] ⊆ (0, 1)` for the urn `Nm`, in `[0, 1]` for the urn `Np`, and
`kl(p_s^+, p_s^-) ≤ B`, then the relative entropy of the laws of the first `m` draws is at most
`m B`. -/
theorem urnLaw_KL_le {m Np Nm T : ℕ} {B : ℝ} (hmT : m < T)
    (hpos : ∀ s < m, ∀ v ≤ s, 0 < ((Nm : ℝ) - v) / ((T : ℝ) - s) ∧ ((Nm : ℝ) - v) / ((T : ℝ) - s) < 1)
    (hplus : ∀ s < m, ∀ v ≤ s, 0 ≤ ((Np : ℝ) - v) / ((T : ℝ) - s) ∧ ((Np : ℝ) - v) / ((T : ℝ) - s) ≤ 1)
    (hkl : ∀ s < m, ∀ v ≤ s,
      klB (((Np : ℝ) - v) / ((T : ℝ) - s)) (((Nm : ℝ) - v) / ((T : ℝ) - s)) ≤ B) :
    KLf (urnLaw m Np T) (urnLaw m Nm T) ≤ m * B := by
  induction m generalizing Np Nm T with
  | zero => simp [KLf, urnLaw, urnProb]
  | succ m ih =>
    -- the first draw: `s = 0`, `v = 0`
    have h00 := hpos 0 (Nat.succ_pos m) 0 le_rfl
    have p00 := hplus 0 (Nat.succ_pos m) 0 le_rfl
    have k00 := hkl 0 (Nat.succ_pos m) 0 le_rfl
    simp only [Nat.cast_zero, sub_zero] at h00 p00 k00
    have hT : 1 ≤ T := by omega
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have hNm0 : (0 : ℝ) < Nm := by
      have := h00.1
      rwa [div_pos_iff_of_pos_right hTr] at this
    have hNmT : (Nm : ℝ) < T := by
      have := h00.2
      rwa [div_lt_one hTr] at this
    have hNpT : (Np : ℝ) ≤ T := by
      have := p00.2
      rwa [div_le_one hTr] at this
    have hNm1 : 1 ≤ Nm := by exact_mod_cast hNm0
    have hNpT' : Np ≤ T := by exact_mod_cast hNpT
    -- the conditional laws of the urn `Nm` given the first draw are positive
    have hposQ : ∀ b : Bool, ∀ w, 0 < urnLaw m (if b then Nm - 1 else Nm) (T - 1) w := by
      intro b w
      cases b
      · refine KLAux.urnLaw_pos_aux (fun s hs v hv => ?_) w
        simp only [Bool.false_eq_true, if_false]
        rw [KLAux.ratio_shift_false hT s v]
        exact hpos (s + 1) (by omega) v (by omega)
      · refine KLAux.urnLaw_pos_aux (fun s hs v hv => ?_) w
        simp only [if_true]
        rw [KLAux.ratio_shift_true hNm1 hT s v]
        exact hpos (s + 1) (by omega) (v + 1) (by omega)
    -- the chain rule
    rw [KLAux.KLf_words_succ (urnLaw (m + 1) Np T) (urnLaw (m + 1) Nm T)
      (fun b => if b then (Np : ℝ) / T else ((T : ℝ) - Np) / T)
      (fun b => if b then (Nm : ℝ) / T else ((T : ℝ) - Nm) / T)
      (fun b => urnLaw m (if b then Np - 1 else Np) (T - 1))
      (fun b => urnLaw m (if b then Nm - 1 else Nm) (T - 1))
      (fun b w => KLAux.urnLaw_cons m Np T b w) (fun b w => KLAux.urnLaw_cons m Nm T b w) ?_
      (fun b w => (hposQ b w).ne') ?_]
    · rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      have hk : (Np : ℝ) / T * Real.log ((Np : ℝ) / T / ((Nm : ℝ) / T))
          + ((T : ℝ) - Np) / T * Real.log (((T : ℝ) - Np) / T / (((T : ℝ) - Nm) / T))
          = klB ((Np : ℝ) / T) ((Nm : ℝ) / T) := by
        unfold klB
        have e1 : ((T : ℝ) - Np) / T = 1 - (Np : ℝ) / T := by field_simp
        have e2 : ((T : ℝ) - Nm) / T = 1 - (Nm : ℝ) / T := by field_simp
        rw [e1, e2]
      -- the induction hypothesis after a true first draw
      have h1 : (Np : ℝ) / T * KLf (urnLaw m (Np - 1) (T - 1)) (urnLaw m (Nm - 1) (T - 1))
          ≤ (Np : ℝ) / T * (m * B) := by
        rcases eq_or_lt_of_le (div_nonneg (Nat.cast_nonneg Np) hTr.le) with h | h
        · rw [← h]; simp
        · refine mul_le_mul_of_nonneg_left ?_ h.le
          have hNp1 : 1 ≤ Np := by
            have : (0 : ℝ) < Np := by rwa [div_pos_iff_of_pos_right hTr] at h
            exact_mod_cast this
          refine ih (by omega) (fun s hs v hv => ?_) (fun s hs v hv => ?_) (fun s hs v hv => ?_)
          · rw [KLAux.ratio_shift_true hNm1 hT s v]
            exact hpos (s + 1) (by omega) (v + 1) (by omega)
          · rw [KLAux.ratio_shift_true hNp1 hT s v]
            exact hplus (s + 1) (by omega) (v + 1) (by omega)
          · rw [KLAux.ratio_shift_true hNm1 hT s v, KLAux.ratio_shift_true hNp1 hT s v]
            exact hkl (s + 1) (by omega) (v + 1) (by omega)
      -- the induction hypothesis after a false first draw
      have h2 : ((T : ℝ) - Np) / T * KLf (urnLaw m Np (T - 1)) (urnLaw m Nm (T - 1))
          ≤ ((T : ℝ) - Np) / T * (m * B) := by
        rcases eq_or_lt_of_le (div_nonneg (sub_nonneg.2 hNpT) hTr.le) with h | h
        · rw [← h]; simp
        · refine mul_le_mul_of_nonneg_left ?_ h.le
          refine ih (by omega) (fun s hs v hv => ?_) (fun s hs v hv => ?_) (fun s hs v hv => ?_)
          · rw [KLAux.ratio_shift_false hT s v]
            exact hpos (s + 1) (by omega) v (by omega)
          · rw [KLAux.ratio_shift_false hT s v]
            exact hplus (s + 1) (by omega) v (by omega)
          · rw [KLAux.ratio_shift_false hT s v, KLAux.ratio_shift_false hT s v]
            exact hkl (s + 1) (by omega) v (by omega)
      have hsum1 : (Np : ℝ) / T + ((T : ℝ) - Np) / T = 1 := by field_simp; ring
      rw [hk]
      have h3 : (Np : ℝ) / T * (m * B) + ((T : ℝ) - Np) / T * (m * B) = m * B := by
        rw [← add_mul, hsum1, one_mul]
      push_cast
      linarith
    · intro b
      cases b
      · simp only [Bool.false_eq_true, if_false]
        exact (div_pos (by linarith) hTr).ne'
      · simp only [if_true]
        exact (div_pos hNm0 hTr).ne'
    · intro b hb
      cases b
      · simp only [Bool.false_eq_true, if_false] at hb ⊢
        have hlt : Np < T := by
          rcases Nat.lt_or_ge Np T with h | h
          · exact h
          · exfalso; apply hb
            have : Np = T := le_antisymm hNpT' h
            rw [this]; simp
        exact (KLAux.urnLaw_prob_aux (by omega) (by omega)).2
      · simp only [if_true] at hb ⊢
        exact (KLAux.urnLaw_prob_aux (by omega) (by omega)).2

/-- The laws of the first `m` draws are probability distributions, and the law of the urn `Nm` is
positive on every word under the assumption `hpos` of `urnLaw_KL_le`. -/
theorem urnLaw_prob {m N T : ℕ} (hmT : m ≤ T) (hN : N ≤ T) :
    (∀ w, 0 ≤ urnLaw m N T w) ∧ ∑ w, urnLaw m N T w = 1 := by
  exact KLAux.urnLaw_prob_aux hmT hN

theorem urnLaw_pos {m N T : ℕ}
    (hpos : ∀ s < m, ∀ v ≤ s, 0 < ((N : ℝ) - v) / ((T : ℝ) - s) ∧ ((N : ℝ) - v) / ((T : ℝ) - s) < 1)
    (w : Fin m → Bool) : 0 < urnLaw m N T w := by
  exact KLAux.urnLaw_pos_aux hpos w

/-- The law of `m` independent Bernoulli draws with success probability `q`. -/
noncomputable def bernLaw (m : ℕ) (q : ℝ) (w : Fin m → Bool) : ℝ :=
  ∏ k, if w k then q else 1 - q

namespace KLAux

theorem bernLaw_cons (m : ℕ) (q : ℝ) (b : Bool) (w : Fin m → Bool) :
    bernLaw (m + 1) q (Fin.cons b w) = (if b then q else 1 - q) * bernLaw m q w := by
  unfold bernLaw
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem bernLaw_sum_aux (m : ℕ) (q : ℝ) : ∑ w, bernLaw m q w = 1 := by
  induction m with
  | zero => simp [bernLaw]
  | succ m ih =>
    rw [sum_words_succ, Fintype.sum_bool]
    simp only [bernLaw_cons, if_true, Bool.false_eq_true, if_false]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

theorem bernLaw_pos_aux {m : ℕ} {q : ℝ} (hq : 0 < q ∧ q < 1) (w : Fin m → Bool) :
    0 < bernLaw m q w :=
  Finset.prod_pos fun k _ => by split_ifs <;> linarith [hq.1, hq.2]

end KLAux

/-- **Lemma B.4(4)** (chain rule for independent draws): `KL = m kl(q₊, q₋)`. -/
theorem bernLaw_KL {m : ℕ} {qp qm : ℝ} (hp : 0 ≤ qp ∧ qp ≤ 1) (hm : 0 < qm ∧ qm < 1) :
    KLf (bernLaw m qp) (bernLaw m qm) = m * klB qp qm := by
  -- the hypothesis `hp` is not needed: the identity holds for every `qp`
  have _ := hp
  induction m with
  | zero => simp [KLf, bernLaw]
  | succ m ih =>
    rw [KLAux.KLf_words_succ (bernLaw (m + 1) qp) (bernLaw (m + 1) qm)
      (fun b => if b then qp else 1 - qp) (fun b => if b then qm else 1 - qm)
      (fun _ => bernLaw m qp) (fun _ => bernLaw m qm)
      (fun b w => KLAux.bernLaw_cons m qp b w) (fun b w => KLAux.bernLaw_cons m qm b w) ?_
      (fun _ w => (KLAux.bernLaw_pos_aux hm w).ne') (fun _ _ => KLAux.bernLaw_sum_aux m qp)]
    · rw [Fintype.sum_bool, Fintype.sum_bool, ih]
      simp only [if_true, Bool.false_eq_true, if_false]
      unfold klB
      push_cast
      ring
    · intro b
      cases b
      · simp only [Bool.false_eq_true, if_false]; linarith [hm.2]
      · simp only [if_true]; linarith [hm.1]

theorem bernLaw_prob {m : ℕ} {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    (∀ w, 0 ≤ bernLaw m q w) ∧ ∑ w, bernLaw m q w = 1 := by
  exact ⟨fun _ => Finset.prod_nonneg fun k _ => by split_ifs <;> linarith [hq.1, hq.2],
    KLAux.bernLaw_sum_aux m q⟩

theorem bernLaw_pos {m : ℕ} {q : ℝ} (hq : 0 < q ∧ q < 1) (w : Fin m → Bool) :
    0 < bernLaw m q w := by
  exact KLAux.bernLaw_pos_aux hq w

end CertifiedEnsembles
