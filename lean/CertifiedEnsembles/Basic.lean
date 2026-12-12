import Mathlib

/-!
# Basic objects

The constant `κ = 7/3 + 3/√2`, the finite-population correction `ρ(m, N)`, the confidence radius
`rad(σ², b; m, N)` of Section 4.4 and Appendix A.1, and averages and sample variances of a
sequence over a range of positions.

Positions in a stream are `0, 1, 2, …`; the paper's query `t` is position `t - 1`.
-/

open Real Finset

namespace CertifiedEnsembles

/-- The constant `κ = 7/3 + 3/√2` of the empirical Bernstein–Serfling inequality. -/
noncomputable def kappa : ℝ := 7 / 3 + 3 / Real.sqrt 2

/-- The finite-population correction `ρ(m, N)` of Bardenet and Maillard (2015):
`1 - (m-1)/N` for `m ≤ N/2` and `(1 - m/N)(1 + 1/m)` for `m > N/2`. -/
noncomputable def rho (m N : ℕ) : ℝ :=
  if 2 * m ≤ N then 1 - ((m : ℝ) - 1) / N else (1 - (m : ℝ) / N) * (1 + 1 / (m : ℝ))

/-- The confidence radius `rad(σ², b; m, N) = √(2ρ(m,N)σ²D/m) + κ b D/m` with confidence budget `D`
(equation (9) of the paper). -/
noncomputable def rad (D σsq b : ℝ) (m N : ℕ) : ℝ :=
  Real.sqrt (2 * rho m N * σsq * D / m) + kappa * b * D / m

/-- The average of `f` over the positions `lo, …, hi - 1`. -/
noncomputable def avg (f : ℕ → ℝ) (lo hi : ℕ) : ℝ :=
  (∑ t ∈ Finset.Ico lo hi, f t) / ((hi : ℝ) - lo)

/-- The (biased) sample variance of `f` over the positions `lo, …, hi - 1`. -/
noncomputable def svar (f : ℕ → ℝ) (lo hi : ℕ) : ℝ :=
  avg (fun t => (f t - avg f lo hi) ^ 2) lo hi

/-! ## The finite-population correction -/

/-- `ρ(m, N) ≥ 0` for `1 ≤ m ≤ N`. -/
theorem rho_nonneg {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : 0 ≤ rho m N := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hN : (0 : ℝ) < N := by linarith
  unfold rho
  split_ifs with h
  · rw [sub_nonneg, div_le_one hN]; linarith
  · apply mul_nonneg
    · rw [sub_nonneg, div_le_one hN]; exact hmN'
    · positivity

/-- `ρ(m, N) ≤ 1` for `1 ≤ m ≤ N` ("one readily verifies", Appendix A.1). -/
theorem rho_le_one {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : rho m N ≤ 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hN : (0 : ℝ) < N := by linarith
  unfold rho
  split_ifs with h
  · have : 0 ≤ ((m : ℝ) - 1) / N := div_nonneg (by linarith) hN.le
    linarith
  · -- `(1 - m/N)(1 + 1/m) = (N - m)(m + 1)/(N m) ≤ 1` since `N < 2m ≤ m² + m`.
    have h' : (N : ℝ) < 2 * m := by exact_mod_cast not_le.mp h
    have hm0 : (0 : ℝ) < m := by linarith
    rw [show (1 - (m : ℝ) / N) * (1 + 1 / m) = ((N - m) * (m + 1)) / (N * m) by
      field_simp]
    rw [div_le_one (by positivity)]
    nlinarith

/-! ## Numerical facts about `κ` -/

namespace BasicAux

/-- `κ = 7/3 + 3√2/2`. -/
theorem kappa_eq : kappa = 7 / 3 + 3 * Real.sqrt 2 / 2 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  unfold kappa
  congr 1
  rw [div_eq_div_iff hpos.ne' two_ne_zero, mul_assoc, h]

/-- `√2 < 1.4143`. -/
theorem sqrt_two_lt : Real.sqrt 2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

end BasicAux

theorem kappa_pos : 0 < kappa := by
  rw [BasicAux.kappa_eq]; positivity

/-- `κ > 1/√2` (proof of Lemma A.3). -/
theorem inv_sqrt_two_lt_kappa : 1 / Real.sqrt 2 < kappa := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  have : 1 / Real.sqrt 2 < 3 / Real.sqrt 2 := by gcongr; norm_num
  unfold kappa
  linarith

theorem one_le_kappa : 1 ≤ kappa := by
  have : 0 ≤ 3 / Real.sqrt 2 := by positivity
  unfold kappa
  linarith

/-- `2κ ≈ 8.91 < 9` (proof of Theorem 2). -/
theorem two_kappa_lt_nine : 2 * kappa < 9 := by
  rw [BasicAux.kappa_eq]
  linarith [BasicAux.sqrt_two_lt]

/-- `2858 ≥ 144 κ² ≈ 2857.5` (proof of Theorem 3). -/
theorem kappa_sq_le : 144 * kappa ^ 2 ≤ 2858 := by
  -- `144 κ² = 1432 + 1008 √2` and `√2 < 1.4143`.
  rw [BasicAux.kappa_eq]
  nlinarith [BasicAux.sqrt_two_lt, BasicAux.sqrt_two_sq]

/-- `6κ ≥ 1` (proof of Theorem 3). -/
theorem one_le_six_kappa : 1 ≤ 6 * kappa := by
  linarith [one_le_kappa]

/-! ## The confidence radius -/

theorem rad_nonneg {D σsq b : ℝ} {m N : ℕ} (hD : 0 ≤ D) (hb : 0 ≤ b) :
    0 ≤ rad D σsq b m N := by
  unfold rad
  have := kappa_pos
  positivity

/-- The radius is nondecreasing in its variance argument. -/
theorem rad_mono_var {D b s₁ s₂ : ℝ} {m N : ℕ} (hD : 0 ≤ D) (hρ : 0 ≤ rho m N)
    (h : s₁ ≤ s₂) : rad D s₁ b m N ≤ rad D s₂ b m N := by
  unfold rad
  gcongr

/-- The radius is nondecreasing in its range argument. -/
theorem rad_mono_range {D σsq b₁ b₂ : ℝ} {m N : ℕ} (hD : 0 ≤ D) (h : b₁ ≤ b₂) :
    rad D σsq b₁ m N ≤ rad D σsq b₂ m N := by
  unfold rad
  have := kappa_pos
  gcongr

/-! ## Averages and sample variances -/

namespace BasicAux

theorem card_Ico_real {lo hi : ℕ} (hlt : lo ≤ hi) :
    ((Finset.Ico lo hi).card : ℝ) = (hi : ℝ) - lo := by
  rw [Nat.card_Ico, Nat.cast_sub hlt]

theorem cast_sub_pos {lo hi : ℕ} (hlt : lo < hi) : (0 : ℝ) < (hi : ℝ) - lo := by
  have : (lo : ℝ) < hi := by exact_mod_cast hlt
  linarith

/-- The deviations from the average sum to zero. -/
theorem sum_sub_avg {f : ℕ → ℝ} {lo hi : ℕ} (hlt : lo < hi) :
    ∑ t ∈ Finset.Ico lo hi, (f t - avg f lo hi) = 0 := by
  have hn := (cast_sub_pos hlt).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_Ico_real hlt.le]
  unfold avg
  field_simp
  ring

end BasicAux

/-- The average over a range splits into the averages over two consecutive subranges. -/
theorem avg_split {f : ℕ → ℝ} {lo mid hi : ℕ} (h₁ : lo < mid) (h₂ : mid < hi) :
    avg f lo hi = ((mid : ℝ) - lo) / ((hi : ℝ) - lo) * avg f lo mid
      + ((hi : ℝ) - mid) / ((hi : ℝ) - lo) * avg f mid hi := by
  have h1 := (BasicAux.cast_sub_pos h₁).ne'
  have h2 := (BasicAux.cast_sub_pos h₂).ne'
  have h3 := (BasicAux.cast_sub_pos (h₁.trans h₂)).ne'
  unfold avg
  rw [← Finset.sum_Ico_consecutive f h₁.le h₂.le]
  field_simp

/-- The average of a function with values in `[l, u]` lies in `[l, u]`. -/
theorem avg_mem_Icc {f : ℕ → ℝ} {lo hi : ℕ} {l u : ℝ} (hlt : lo < hi)
    (hf : ∀ t ∈ Finset.Ico lo hi, l ≤ f t ∧ f t ≤ u) : l ≤ avg f lo hi ∧ avg f lo hi ≤ u := by
  have hn := BasicAux.cast_sub_pos hlt
  have hcard := BasicAux.card_Ico_real hlt.le
  unfold avg
  constructor
  · rw [le_div_iff₀ hn]
    have := Finset.card_nsmul_le_sum (Finset.Ico lo hi) f l (fun t ht => (hf t ht).1)
    rw [nsmul_eq_mul, hcard] at this
    linarith
  · rw [div_le_iff₀ hn]
    have := Finset.sum_le_card_nsmul (Finset.Ico lo hi) f u (fun t ht => (hf t ht).2)
    rw [nsmul_eq_mul, hcard] at this
    linarith

theorem svar_nonneg (f : ℕ → ℝ) {lo hi : ℕ} (hlt : lo < hi) : 0 ≤ svar f lo hi := by
  unfold svar avg
  exact div_nonneg (Finset.sum_nonneg (fun t _ => sq_nonneg _)) (BasicAux.cast_sub_pos hlt).le

/-- The sample variance of values in an interval of length `u - l` is at most `(u - l)²/4`. -/
theorem svar_le_of_mem_Icc {f : ℕ → ℝ} {lo hi : ℕ} {l u : ℝ} (hlt : lo < hi)
    (hf : ∀ t ∈ Finset.Ico lo hi, l ≤ f t ∧ f t ≤ u) : svar f lo hi ≤ (u - l) ^ 2 / 4 := by
  have hn := BasicAux.cast_sub_pos hlt
  have hcard := BasicAux.card_Ico_real hlt.le
  have hzero := BasicAux.sum_sub_avg (f := f) hlt
  unfold svar
  set a := avg f lo hi with ha
  -- `(f - a)² = (f - c)² + 2(c - a)(f - a) - (a - c)²` with `c = (l + u)/2`, and
  -- `(f - c)² ≤ (u - l)²/4`; the linear terms sum to zero.
  have key : ∀ t ∈ Finset.Ico lo hi,
      (f t - a) ^ 2 ≤ (u - l) ^ 2 / 4 + 2 * ((l + u) / 2 - a) * (f t - a) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hf t ht
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (a - (l + u) / 2)]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hzero, nsmul_eq_mul,
    hcard] at hsum
  show (∑ t ∈ Finset.Ico lo hi, (f t - a) ^ 2) / ((hi : ℝ) - lo) ≤ (u - l) ^ 2 / 4
  rw [div_le_iff₀ hn]
  linarith

/-- For values in `{0, 1}`, the sample variance equals `â(1 - â)`. -/
theorem svar_of_binary {f : ℕ → ℝ} {lo hi : ℕ} (hlt : lo < hi)
    (hf : ∀ t ∈ Finset.Ico lo hi, f t = 0 ∨ f t = 1) :
    svar f lo hi = avg f lo hi * (1 - avg f lo hi) := by
  have hn := BasicAux.cast_sub_pos hlt
  have hcard := BasicAux.card_Ico_real hlt.le
  have hzero := BasicAux.sum_sub_avg (f := f) hlt
  unfold svar
  set a := avg f lo hi with ha
  have key : ∀ t ∈ Finset.Ico lo hi,
      (f t - a) ^ 2 = (1 - 2 * a) * (f t - a) + a * (1 - a) := by
    intro t ht
    rcases hf t ht with h | h <;> rw [h] <;> ring
  show (∑ t ∈ Finset.Ico lo hi, (f t - a) ^ 2) / ((hi : ℝ) - lo) = a * (1 - a)
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, hzero,
    Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp
  ring

end CertifiedEnsembles
