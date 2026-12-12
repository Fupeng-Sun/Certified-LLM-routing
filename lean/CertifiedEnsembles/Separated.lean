import CertifiedEnsembles.FiniteDet
import CertifiedEnsembles.Ladder

/-!
# Theorem 3 (regret on separated instances), deterministic part

Lemma A.3 (block-radius compensation), Lemma A.4 (uniform error bounds) and the deterministic part
of Theorem 3: on the event `𝒢`, the algorithm stops at or before the first checkpoint at or beyond
`m_Δ = ⌈2858 D/Δ²⌉`, and its exploration and regret are bounded in terms of `m_Δ`.
-/

open Real Finset

namespace CertifiedEnsembles

/-- The function `u(m) = √(D/m) + D/m` of Lemma A.3. -/
noncomputable def uFun (D m : ℝ) : ℝ := Real.sqrt (D / m) + D / m

/-- Lemma A.3, first claim: the weight of a block compensates the growth of its radius. -/
theorem lemmaA3_block {D : ℝ} (hD : 0 ≤ D) {m' m N : ℕ} (h1 : 1 ≤ m') (h2 : m' ≤ m) (hN : m' ≤ N) :
    (m' : ℝ) / m * rad D (1 / 4) 1 m' N ≤ 1 / Real.sqrt 2 * Real.sqrt (D / m) + kappa * D / m ∧
      1 / Real.sqrt 2 * Real.sqrt (D / m) + kappa * D / m ≤ kappa * uFun D m := by
  have hm'pos : (0 : ℝ) < m' := by exact_mod_cast h1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le h1 h2)
  have hm'm : (m' : ℝ) ≤ m := by exact_mod_cast h2
  have hρ0 := rho_nonneg h1 hN
  have hρ1 := rho_le_one h1 hN
  have hsq2 : 0 < Real.sqrt 2 := by positivity
  have hDm : 0 ≤ D / m := div_nonneg hD hmpos.le
  have hκ := inv_sqrt_two_lt_kappa
  constructor
  · unfold rad
    rw [mul_add]
    have e2 : (m' : ℝ) / m * (kappa * 1 * D / m') = kappa * D / m := by field_simp
    rw [e2]
    refine add_le_add ?_ le_rfl
    -- compare the squares of the two nonnegative sides
    have hX : 0 ≤ 2 * rho m' N * (1 / 4) * D / m' := by positivity
    have hA : 0 ≤ (m' : ℝ) / m * Real.sqrt (2 * rho m' N * (1 / 4) * D / m') := by positivity
    have hB : 0 ≤ 1 / Real.sqrt 2 * Real.sqrt (D / m) := by positivity
    rw [← sq_le_sq₀ hA hB, mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hDm, div_pow, div_pow,
      one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiff : 1 / 2 * (D / m) - (m' : ℝ) ^ 2 / m ^ 2 * (2 * rho m' N * (1 / 4) * D / m')
        = (m - m' * rho m' N) * D / (2 * m ^ 2) := by
      field_simp
      ring
    have hnum : 0 ≤ (m - m' * rho m' N) * D / (2 * m ^ 2) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg _ hD
      nlinarith
    linarith
  · unfold uFun
    have h3 : 1 / Real.sqrt 2 * Real.sqrt (D / m) ≤ kappa * Real.sqrt (D / m) :=
      mul_le_mul_of_nonneg_right hκ.le (Real.sqrt_nonneg _)
    have h4 : kappa * D / m = kappa * (D / m) := by ring
    rw [h4, mul_add]
    linarith

/-- Lemma A.3, second claim: `rad(σ², b; m, N) ≤ b κ u(m)` for `σ² ≤ b²/4`. -/
theorem lemmaA3_var {D σsq b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hσ0 : 0 ≤ σsq) (hσ : σsq ≤ b ^ 2 / 4)
    {m N : ℕ} (h1 : 1 ≤ m) (hN : m ≤ N) : rad D σsq b m N ≤ b * kappa * uFun D m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast h1
  have hρ0 := rho_nonneg h1 hN
  have hρ1 := rho_le_one h1 hN
  have hDm : 0 ≤ D / m := div_nonneg hD hmpos.le
  have hκ1 := one_le_kappa
  have hκ0 := kappa_pos
  unfold rad uFun
  have hbk : 0 ≤ b * kappa := mul_nonneg hb hκ0.le
  have h1' : Real.sqrt (2 * rho m N * σsq * D / m) ≤ b * kappa * Real.sqrt (D / m) := by
    rw [Real.sqrt_le_left (mul_nonneg hbk (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hDm]
    have e : 2 * rho m N * σsq * D / m = (2 * rho m N * σsq) * (D / m) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hDm
    have hρσ : rho m N * σsq ≤ σsq := by nlinarith
    have hk2 : 1 ≤ kappa ^ 2 := by nlinarith
    have hb2 : b ^ 2 ≤ b ^ 2 * kappa ^ 2 := by nlinarith [sq_nonneg b]
    nlinarith [sq_nonneg b]
  have h2' : kappa * b * D / m = b * kappa * (D / m) := by ring
  rw [h2', mul_add]
  linarith

theorem uFun_antitone {D : ℝ} (hD : 0 ≤ D) {m m' : ℝ} (hm : 0 < m) (h : m ≤ m') :
    uFun D m' ≤ uFun D m := by
  unfold uFun
  have h1 : D / m' ≤ D / m := div_le_div_of_nonneg_left hD hm h
  exact add_le_add (Real.sqrt_le_sqrt h1) h1

/-! ## Auxiliary facts about checkpoints and averages -/

namespace SeparatedAux

open FiniteModel

variable {E : Type*} {M : FiniteModel E}

theorem m_mono (hv : M.Valid) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.R) : M.m i ≤ M.m j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hv.m_lt k (by omega)).le

theorem m_strict (hv : M.Valid) {i j : ℕ} (hij : i < j) (hj : j ≤ M.R) : M.m i < M.m j :=
  (hv.m_lt i (by omega)).trans_le (SeparatedAux.m_mono hv hij hj)

theorem m_lt_T (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : M.m i < M.T :=
  (SeparatedAux.m_mono hv hi le_rfl).trans_lt hv.m_R_lt

theorem m_pos (hv : M.Valid) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) : 0 < M.m i := by
  have h := SeparatedAux.m_strict hv (show 0 < i by omega) hiR
  rwa [hv.m_zero] at h

theorem T_pos (hv : M.Valid) : 0 < M.T := (Nat.zero_le _).trans_lt hv.m_R_lt

theorem cmax_nonneg (hv : M.Valid) : 0 ≤ M.cmax :=
  ((hv.c_nonneg M.triv 0 (SeparatedAux.T_pos hv)).trans (hv.c_le_call M.triv 0 (SeparatedAux.T_pos hv))).trans
    (hv.call_le 0 (SeparatedAux.T_pos hv))

/-- `T - m_i > 0` as a real number. -/
theorem T_sub_m_pos (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : (0 : ℝ) < (M.T : ℝ) - M.m i := by
  have : ((M.m i : ℕ) : ℝ) < M.T := by exact_mod_cast SeparatedAux.m_lt_T hv hi
  linarith

theorem scale_pos (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : 0 < M.scale i := by
  unfold FiniteModel.scale
  have := SeparatedAux.T_sub_m_pos hv hi
  have hT : (0 : ℝ) < M.T := by exact_mod_cast SeparatedAux.T_pos hv
  positivity

theorem one_le_scale (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : 1 ≤ M.scale i := by
  unfold FiniteModel.scale
  rw [one_le_div (SeparatedAux.T_sub_m_pos hv hi)]
  have : (0 : ℝ) ≤ M.m i := Nat.cast_nonneg _
  linarith

/-- `T/(T - m_i) ≤ 2` if `m_R ≤ T/2`. -/
theorem scale_le_two (hv : M.Valid) (hhalf : 2 * M.m M.R ≤ M.T) {i : ℕ} (hi : i ≤ M.R) :
    M.scale i ≤ 2 := by
  unfold FiniteModel.scale
  rw [div_le_iff₀ (SeparatedAux.T_sub_m_pos hv hi)]
  have h : 2 * M.m i ≤ M.T := le_trans (Nat.mul_le_mul_left 2 (SeparatedAux.m_mono hv hi le_rfl)) hhalf
  have h' : (2 : ℝ) * M.m i ≤ M.T := by exact_mod_cast h
  linarith

/-- The reduced target `α_i` is nonincreasing in `i`. -/
theorem alphaRed_anti (hv : M.Valid) {i k : ℕ} (hik : i ≤ k) (hkR : k ≤ M.R) :
    M.alphaRed k ≤ M.alphaRed i := by
  unfold FiniteModel.alphaRed
  apply max_le_max _ le_rfl
  have hTi := SeparatedAux.T_sub_m_pos hv (hik.trans hkR)
  have hTk := SeparatedAux.T_sub_m_pos hv hkR
  have hm : (M.m i : ℝ) ≤ M.m k := by exact_mod_cast SeparatedAux.m_mono hv hik hkR
  have hT : (0 : ℝ) ≤ M.T := Nat.cast_nonneg _
  rw [div_le_div_iff₀ hTk hTi]
  nlinarith [mul_nonneg (mul_nonneg hT (sub_nonneg.mpr hm)) (sub_nonneg.mpr hv.α_lt_one.le)]

/-- A sum over a range is the length of the range times the average. -/
theorem sum_eq_mul_avg (f : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ t ∈ Finset.Ico lo hi, f t = ((hi : ℝ) - lo) * avg f lo hi := by
  unfold avg
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h; simp
  · have : ((hi : ℝ) - lo) ≠ 0 := by
      have : (lo : ℝ) < hi := by exact_mod_cast h
      linarith
    field_simp

theorem a_mem (hv : M.Valid) (e : E) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ M.T) :
    0 ≤ avg (M.a e) lo hi ∧ avg (M.a e) lo hi ≤ 1 :=
  avg_mem_Icc hlt fun t ht => by
    rcases hv.a_bin e t ((Finset.mem_Ico.mp ht).2.trans_le hhi) with h | h <;> rw [h] <;> norm_num

theorem a_triv_avg (hv : M.Valid) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ M.T) :
    avg (M.a M.triv) lo hi = 1 := by
  have h := avg_mem_Icc (f := M.a M.triv) (l := 1) (u := 1) hlt fun t ht => by
    rw [hv.a_triv t ((Finset.mem_Ico.mp ht).2.trans_le hhi)]; exact ⟨le_rfl, le_rfl⟩
  exact le_antisymm h.2 h.1

theorem c_mem (hv : M.Valid) (e : E) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ M.T) :
    0 ≤ avg (M.c e) lo hi ∧ avg (M.c e) lo hi ≤ M.cmax :=
  avg_mem_Icc hlt fun t ht => by
    have ht' := (Finset.mem_Ico.mp ht).2.trans_le hhi
    exact ⟨hv.c_nonneg e t ht', (hv.c_le_call e t ht').trans (hv.call_le t ht')⟩

/-- The total cost of observing the first `n` queries and then deploying `e` exceeds `T c(e)` by at
most `n c_max`. -/
theorem regret_le (hv : M.Valid) (e : E) {n : ℕ} (hn : n ≤ M.T) :
    ∑ t ∈ Finset.range n, M.call t + ∑ t ∈ Finset.Ico n M.T, M.c e t - M.T * M.cBar e
      ≤ n * M.cmax := by
  have hcb : (M.T : ℝ) * M.cBar e
      = ∑ t ∈ Finset.range n, M.c e t + ∑ t ∈ Finset.Ico n M.T, M.c e t := by
    rw [Finset.sum_range_add_sum_Ico _ hn, Finset.range_eq_Ico, SeparatedAux.sum_eq_mul_avg _ (Nat.zero_le _)]
    unfold FiniteModel.cBar
    simp
  rw [hcb]
  have h : ∑ t ∈ Finset.range n, (M.call t - M.c e t) ≤ ∑ t ∈ Finset.range n, M.cmax :=
    Finset.sum_le_sum fun t ht => by
      have ht' : t < M.T := (Finset.mem_range.mp ht).trans_le hn
      linarith [hv.c_nonneg e t ht', hv.call_le t ht']
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

end SeparatedAux

namespace FiniteModel

variable {E : Type*} [Fintype E] [DecidableEq E] {M : FiniteModel E}


/-- Lemma A.4 (uniform error bounds): if `m_R ≤ T/2`, then on `𝒢` every `mm ≥ 1`, every checkpoint
`i` with `m_i ≥ mm`, every later checkpoint `j` and every ensemble satisfy the bounds (A.8), with
`u = u(mm)`. -/
theorem lemmaA4 (hv : M.Valid) (hhalf : 2 * M.m M.R ≤ M.T) (hG : M.Good) {mm : ℕ} (hmm : 1 ≤ mm)
    {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) (him : mm ≤ M.m i) (e : E) :
    M.aHat i e ≤ M.aBar e + kappa * uFun M.D mm ∧
    M.aBar e - 3 * kappa * uFun M.D mm ≤ M.aLow i e ∧
    M.cUp i e ≤ M.cBar e + 3 * kappa * M.cmax * uFun M.D mm ∧
    M.cBar e - 3 * kappa * M.cmax * uFun M.D mm ≤ M.cLow i e ∧
    M.cBar e ≤ M.cUp i e ∧
    ∀ j, i < j → j ≤ M.R →
      ∀ q ∈ Set.Icc (M.Ilo i j e) (M.Ihi i j e), q ≤ M.aBar e + 6 * kappa * uFun M.D mm := by
  set u := uFun M.D mm with hu
  have hD := hv.D_nonneg
  have hκ := kappa_pos
  have hmT := SeparatedAux.m_lt_T hv hiR
  have hmi := SeparatedAux.m_pos hv hi hiR
  have hT := SeparatedAux.T_pos hv
  have hmm' : (0 : ℝ) < mm := by exact_mod_cast hmm
  have him' : (mm : ℝ) ≤ M.m i := by exact_mod_cast him
  have hu_i : uFun M.D (M.m i) ≤ u := uFun_antitone hD hmm' him'
  have hu0 : 0 ≤ u := add_nonneg (Real.sqrt_nonneg _) (div_nonneg hD hmm'.le)
  have hκu0 : 0 ≤ kappa * u := mul_nonneg hκ.le hu0
  have hs1 := SeparatedAux.one_le_scale hv hiR
  have hs2 := SeparatedAux.scale_le_two hv hhalf hiR
  have hc0 := SeparatedAux.cmax_nonneg hv
  -- the radius of the agreement
  have haHat := SeparatedAux.a_mem hv e hmi hmT.le
  change 0 ≤ M.aHat i e ∧ M.aHat i e ≤ 1 at haHat
  have hvarA0 : 0 ≤ M.varA i e := mul_nonneg haHat.1 (by linarith [haHat.2])
  have hvarA1 : M.varA i e ≤ 1 ^ 2 / 4 := by
    unfold varA; nlinarith [sq_nonneg (M.aHat i e - 1 / 2)]
  have hradA : M.radA i e ≤ 1 * kappa * uFun M.D (M.m i) :=
    lemmaA3_var hD zero_le_one hvarA0 hvarA1 (by omega) hmT.le
  have hradA' : M.radA i e ≤ kappa * u := by
    have := mul_le_mul_of_nonneg_left hu_i hκ.le
    linarith
  have hradA0 : 0 ≤ M.radA i e := rad_nonneg hD zero_le_one
  -- the radius of the cost
  have hvarC0 : 0 ≤ M.varC i e := svar_nonneg _ hmi
  have hvarC1 : M.varC i e ≤ M.cmax ^ 2 / 4 := by
    have h := svar_le_of_mem_Icc (f := M.c e) (l := 0) (u := M.cmax) hmi fun t ht => by
      have ht' := (Finset.mem_Ico.mp ht).2.trans hmT
      exact ⟨hv.c_nonneg e t ht', (hv.c_le_call e t ht').trans (hv.call_le t ht')⟩
    simpa using h
  have hradC : M.radC i e ≤ M.cmax * kappa * uFun M.D (M.m i) :=
    lemmaA3_var hD hc0 hvarC0 hvarC1 (by omega) hmT.le
  have hradC' : M.radC i e ≤ kappa * M.cmax * u := by
    have := mul_le_mul_of_nonneg_left hu_i (mul_nonneg hc0 hκ.le)
    linarith
  have hradC0 : 0 ≤ M.radC i e := rad_nonneg hD hc0
  -- the statements of `𝒢` at checkpoint `i`
  have hGa := abs_le.mp (hG.1 i hi hiR e).1
  have hGc := abs_le.mp (hG.1 i hi hiR e).2.1
  have hsA : M.scale i * M.radA i e ≤ 2 * M.radA i e := mul_le_mul_of_nonneg_right hs2 hradA0
  have hsC : M.scale i * M.radC i e ≤ 2 * M.radC i e := mul_le_mul_of_nonneg_right hs2 hradC0
  have hsC1 : M.radC i e ≤ M.scale i * M.radC i e := le_mul_of_one_le_left hradC0 hs1
  have hcBar := SeparatedAux.c_mem hv e hT le_rfl
  change 0 ≤ M.cBar e ∧ M.cBar e ≤ M.cmax at hcBar
  have haBar := SeparatedAux.a_mem hv e hT le_rfl
  change 0 ≤ M.aBar e ∧ M.aBar e ≤ 1 at haBar
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · unfold aLow
    split_ifs with het
    · linarith
    · exact le_trans (by linarith) (le_max_left _ _)
  · unfold cUp
    exact le_trans (min_le_left _ _) (by linarith)
  · unfold cLow
    exact le_trans (by linarith) (le_max_left _ _)
  · unfold cUp
    exact le_min (by linarith) hcBar.2
  · intro j hij hjR q hq
    by_cases het : e = M.triv
    · have hq1 : q = 1 := by
        have h := hq
        unfold Ilo Ihi at h
        rw [if_pos het, if_pos het] at h
        exact le_antisymm h.2 h.1
      have h1 : M.aBar e = 1 := by
        rw [het]
        exact SeparatedAux.a_triv_avg hv hT le_rfl
      rw [hq1, h1]
      linarith
    · have hqhi := hq.2
      unfold Ihi at hqhi
      rw [if_neg het] at hqhi
      have hq' : q ≤ M.aHat i e + M.rA i j e :=
        le_trans hqhi (le_trans (min_le_right _ _) (min_le_left _ _))
      have hmij := SeparatedAux.m_strict hv hij hjR
      have hmjT := SeparatedAux.m_lt_T hv hjR
      have hmj' : (0 : ℝ) < M.m j := by exact_mod_cast (hmi.trans hmij)
      have hmij' : (M.m i : ℝ) < M.m j := by exact_mod_cast hmij
      have hblock := lemmaA3_block hD (m' := M.m j - M.m i) (m := M.m j) (N := M.T - M.m i)
        (by omega) (by omega) (by omega)
      have hcast : ((M.m j - M.m i : ℕ) : ℝ) = (M.m j : ℝ) - M.m i := Nat.cast_sub hmij.le
      rw [hcast] at hblock
      have hu_j : uFun M.D (M.m j) ≤ u :=
        uFun_antitone hD hmm' (by exact_mod_cast (him.trans hmij.le))
      have hκu_j : kappa * uFun M.D (M.m j) ≤ kappa * u := mul_le_mul_of_nonneg_left hu_j hκ.le
      have hw0 : 0 ≤ ((M.m j : ℝ) - M.m i) / M.m j := div_nonneg (by linarith) hmj'.le
      have hw1 : ((M.m j : ℝ) - M.m i) / M.m j ≤ 1 := by
        rw [div_le_one hmj']
        have : (0 : ℝ) ≤ M.m i := Nat.cast_nonneg _
        linarith
      have hsA0 : 0 ≤ M.scale i * M.radA i e := mul_nonneg (SeparatedAux.scale_pos hv hiR).le hradA0
      have hrA : M.rA i j e ≤ M.scale i * M.radA i e
          + ((M.m j : ℝ) - M.m i) / M.m j * rad M.D (1 / 4) 1 (M.m j - M.m i) (M.T - M.m i) := by
        unfold rA
        rw [mul_add]
        have := mul_le_of_le_one_left hsA0 hw1
        linarith
      linarith [hblock.1, hblock.2]

/-- The separation assumption of Theorem 3 implies that `e⋆` is the unique cheapest feasible
ensemble. -/
theorem estar_unique (hv : M.Valid) {estar : E} {Δ : ℝ} (hΔ : 0 < Δ) (hc : 0 < M.cmax)
    (hsep : ∀ e, e ≠ estar → M.aBar e ≤ M.alphaRed M.R - Δ ∨ M.cBar estar + Δ * M.cmax ≤ M.cBar e)
    {e : E} (he : M.α ≤ M.aBar e) (hne : e ≠ estar) : M.cBar estar < M.cBar e := by
  rcases hsep e hne with h | h
  · have := (alphaRed_spec hv le_rfl).2
    linarith
  · have := mul_pos hΔ hc
    linarith

/-- Theorem 3, deterministic part: on `𝒢`, with the checkpoints of Section 4.3, `m† ≤ T/2` and an
instance separated with margin `Δ ∈ (0, 1]`, if `m₁ ≤ m_Δ ≤ m†` for `m_Δ = ⌈2858 D/Δ²⌉`, then the
algorithm stops at or before the first checkpoint at or beyond `m_Δ`, `m_τ ≤ β m_Δ + 1` and the
regret is at most `c_max (2β m_Δ + 1)`. -/
theorem thm3_det (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hhalf : 2 * mdag ≤ M.T) (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (estar : E)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hstar_min : ∀ e, M.α ≤ M.aBar e → M.cBar estar ≤ M.cBar e)
    (hsep_star : M.α + Δ ≤ M.aBar estar)
    (hsep : ∀ e, e ≠ estar → M.aBar e ≤ M.alphaRed M.R - Δ ∨ M.cBar estar + Δ * M.cmax ≤ M.cBar e)
    (hm1 : m1 ≤ ⌈2858 * M.D / Δ ^ 2⌉₊) (hcap : ⌈2858 * M.D / Δ ^ 2⌉₊ ≤ mdag) :
    M.tau inc ≤ firstAtLeast M.m M.R (⌈2858 * M.D / Δ ^ 2⌉₊ : ℝ) ∧
      (M.m (M.tau inc) : ℝ) ≤ β * ⌈2858 * M.D / Δ ^ 2⌉₊ + 1 ∧
      M.Ctot inc - M.T * M.cBar estar ≤ M.cmax * (2 * β * ⌈2858 * M.D / Δ ^ 2⌉₊ + 1) := by
  classical
  set mD : ℕ := ⌈2858 * M.D / Δ ^ 2⌉₊ with hmD
  have hD := hv.D_nonneg
  have hκ := kappa_pos
  have hc0 := SeparatedAux.cmax_nonneg hv
  have hβ : 1 < β := hlad.one_lt_β
  have hm1pos : 1 ≤ m1 := hlad.one_le_m1
  have hmD1 : 1 ≤ mD := hm1pos.trans hm1
  have hmD' : (0 : ℝ) < mD := by exact_mod_cast hmD1
  have hT := SeparatedAux.T_pos hv
  obtain ⟨-, -, -, -, hmR, -⟩ := hlad.basic
  have hhalf' : 2 * M.m M.R ≤ M.T := by rw [hmR]; exact hhalf
  -- every error term with `m = m_Δ` is at most `3Δ/4`: `6κu(m_Δ) ≤ 3Δ/4`
  set u := uFun M.D mD with hu
  have hu0 : 0 ≤ u := add_nonneg (Real.sqrt_nonneg _) (div_nonneg hD hmD'.le)
  have hκu : 6 * kappa * u ≤ 3 / 4 * Δ := by
    have hκ1 := one_le_kappa
    have hκ2 := kappa_sq_le
    have hceil : 2858 * M.D / Δ ^ 2 ≤ (mD : ℝ) := Nat.le_ceil _
    have hΔ2 : 0 < Δ ^ 2 := by positivity
    set x := M.D / mD with hx
    have hx0 : 0 ≤ x := div_nonneg hD hmD'.le
    have hx1 : x * 2858 ≤ Δ ^ 2 := by
      rw [div_le_iff₀ hΔ2] at hceil
      rw [hx, div_mul_eq_mul_div, div_le_iff₀ hmD']
      linarith
    have hx2 : 144 * kappa ^ 2 * x ≤ Δ ^ 2 := by nlinarith
    have hsx : 12 * kappa * Real.sqrt x ≤ Δ := by
      have h12 : 0 ≤ 12 * kappa * Real.sqrt x := by positivity
      rw [← sq_le_sq₀ h12 hΔ0.le, mul_pow, Real.sq_sqrt hx0]
      nlinarith
    have hkx : 24 * kappa * x ≤ Δ := by
      have h1 : 24 * kappa * x ≤ 144 * kappa ^ 2 * x := by
        nlinarith [mul_nonneg (mul_nonneg hκ.le (by linarith : (0 : ℝ) ≤ 6 * kappa - 1)) hx0]
      have h2 : Δ ^ 2 ≤ Δ := by nlinarith
      linarith
    show 6 * kappa * (Real.sqrt x + x) ≤ 3 / 4 * Δ
    nlinarith
  have hκu0 : 0 ≤ kappa * u := mul_nonneg hκ.le hu0
  have hαR := alphaRed_spec hv (le_refl M.R)
  have hα1 := hv.α_lt_one
  -- the trivial ensemble is not agreement-separated
  have hnotsep_triv : ¬ M.aBar M.triv ≤ M.alphaRed M.R - Δ := by
    rw [show M.aBar M.triv = 1 from SeparatedAux.a_triv_avg hv hT le_rfl]
    linarith [hαR.2]
  -- `e⋆` is certified at every checkpoint with `m_k ≥ m_Δ`
  have hcertA : ∀ k, 1 ≤ k → k ≤ M.R → mD ≤ M.m k → M.certified k estar := by
    intro k hk1 hkR hkm
    have hA := (lemmaA4 hv hhalf' hG hmD1 hk1 hkR hkm estar).2.1
    have := (alphaRed_spec hv hkR).2
    show M.alphaRed k ≤ M.aLow k estar
    linarith
  -- no agreement-separated ensemble is certified at such a checkpoint
  have hnotcert : ∀ k, 1 ≤ k → k ≤ M.R → mD ≤ M.m k → ∀ e,
      M.aBar e ≤ M.alphaRed M.R - Δ → ¬ M.certified k e := by
    intro k hk1 hkR hkm e hsepe hcert
    have het : e ≠ M.triv := by
      rintro rfl
      exact hnotsep_triv hsepe
    have hA := (lemmaA4 hv hhalf' hG hmD1 hk1 hkR hkm e).1
    have hanti := SeparatedAux.alphaRed_anti hv hkR le_rfl
    have haBar0 : 0 ≤ M.aBar e := (SeparatedAux.a_mem hv e hT le_rfl).1
    have hcert' : M.alphaRed k ≤ M.aLow k e := hcert
    unfold aLow at hcert'
    rw [if_neg het] at hcert'
    have hsr : 0 ≤ M.scale k * M.radA k e :=
      mul_nonneg (SeparatedAux.scale_pos hv hkR).le (rad_nonneg hD zero_le_one)
    rcases le_max_iff.mp hcert' with h | h
    · linarith
    · linarith
  -- if `c_max > 0`, then the incumbent at such a checkpoint is `e⋆`
  have hinc_star : ∀ k, 1 ≤ k → k ≤ M.R → mD ≤ M.m k → 0 < M.cmax → inc k = estar := by
    intro k hk1 hkR hkm hcpos
    by_contra hne
    obtain ⟨hcertk, hmin⟩ := hinc k hk1 hkR
    have hle := hmin estar (hcertA k hk1 hkR hkm)
    rcases hsep (inc k) hne with h | h
    · exact hnotcert k hk1 hkR hkm (inc k) h hcertk
    · have h1 := (lemmaA4 hv hhalf' hG hmD1 hk1 hkR hkm estar).2.2.1
      have h2 := (lemmaA4 hv hhalf' hG hmD1 hk1 hkR hkm (inc k)).2.2.2.2.1
      have h3 := mul_le_mul_of_nonneg_right hκu hc0
      have h4 := mul_pos hΔ0 hcpos
      linarith
  -- the first checkpoint `i_Δ` at or beyond `m_Δ`
  set iD := firstAtLeast M.m M.R (mD : ℝ) with hiD
  obtain ⟨hiD1, hiDR, hiDm, hiDmin⟩ :=
    hlad.firstAtLeast_spec (x := (mD : ℝ)) hmD' (by exact_mod_cast hcap)
  have hiDm' : mD ≤ M.m iD := by exact_mod_cast hiDm
  have hiDle : (M.m iD : ℝ) ≤ β * mD + 1 :=
    hlad.firstAtLeast_le (by exact_mod_cast hm1) (by exact_mod_cast hcap)
  -- the lookahead test holds at `i_Δ`
  have hstop : M.stopRule inc iD := by
    intro j hj
    have hjJ := hv.J_sub _ _ hj
    unfold Cont
    apply Finset.le_inf
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨-, heL, hne⟩ := he
    apply WithTop.coe_le_coe.mpr
    have hkey : M.cUp iD (inc iD) ≤ M.cLow iD e := by
      rcases hc0.lt_or_eq with hcpos | hczero
      · have hinc' := hinc_star iD hiD1 hiDR hiDm' hcpos
        rw [hinc'] at hne ⊢
        rcases hsep e hne with h | h
        · exfalso
          have het : e ≠ M.triv := by
            rintro rfl
            exact hnotsep_triv h
          rcases heL with heL | ⟨hIne, hsup⟩
          · exact het heL
          have hqb := (lemmaA4 hv hhalf' hG hmD1 hiD1 hiDR hiDm' e).2.2.2.2.2 j hjJ.1 hjJ.2
          have hanti := SeparatedAux.alphaRed_anti hv hjJ.2 le_rfl
          have haBar0 : 0 ≤ M.aBar e := (SeparatedAux.a_mem hv e hT le_rfl).1
          have hsSup : sSup (M.aLowQ j '' Set.Icc (M.Ilo iD j e) (M.Ihi iD j e))
              ≤ M.alphaRed M.R - Δ / 4 := by
            apply csSup_le ((Set.nonempty_Icc.mpr hIne).image _)
            rintro _ ⟨q, hq, rfl⟩
            have hq' := hqb q hq
            unfold aLowQ
            have hsr : 0 ≤ M.scale j * rad M.D (q * (1 - q)) 1 (M.m j) M.T :=
              mul_nonneg (SeparatedAux.scale_pos hv hjJ.2).le (rad_nonneg hD zero_le_one)
            apply max_le
            · linarith
            · linarith
          linarith
        · have h1 := (lemmaA4 hv hhalf' hG hmD1 hiD1 hiDR hiDm' estar).2.2.1
          have h2 := (lemmaA4 hv hhalf' hG hmD1 hiD1 hiDR hiDm' e).2.2.2.1
          have h3 := mul_le_mul_of_nonneg_right hκu hc0
          have h4 := mul_nonneg hΔ0.le hc0
          linarith
      · have h1 : M.cUp iD (inc iD) ≤ M.cmax := min_le_right _ _
        have h2 : 0 ≤ M.cLow iD e := le_max_right _ _
        linarith
    unfold stopVal contVal
    have hTm := (SeparatedAux.T_sub_m_pos hv hiDR).le
    have hjm : (0 : ℝ) ≤ (M.m j : ℝ) - M.m iD := by
      have : (M.m iD : ℝ) < M.m j := by exact_mod_cast SeparatedAux.m_strict hv hjJ.1 hjJ.2
      linarith
    have ho : 0 ≤ M.oLowBlock iD j e := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hkey hTm
    have h2 := mul_nonneg hjm ho
    linarith
  -- the algorithm stops at or before `i_Δ`
  obtain ⟨htau1, htauR, -, htaumin⟩ := tau_spec hv inc
  have hτ : M.tau inc ≤ iD := by
    by_contra h
    exact (htaumin iD hiD1 (not_le.mp h)).2 hstop
  have hmτ : (M.m (M.tau inc) : ℝ) ≤ M.m iD := by exact_mod_cast SeparatedAux.m_mono hv hτ hiDR
  have hβmD : 0 ≤ β * mD := mul_nonneg (by linarith) hmD'.le
  refine ⟨hτ, by linarith, ?_⟩
  -- the regret
  by_cases hehat : M.ehat inc = estar
  · have h := SeparatedAux.regret_le hv estar (SeparatedAux.m_lt_T hv htauR).le
    unfold Ctot
    rw [hehat]
    have h2 := mul_le_mul_of_nonneg_right
      (show (M.m (M.tau inc) : ℝ) ≤ 2 * β * mD + 1 by linarith) hc0
    linarith
  · rcases hc0.lt_or_eq with hcpos | hczero
    · -- the algorithm stopped before `i_Δ`
      have hτlt : M.tau inc < iD := by
        rcases hτ.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hehat
          show inc (M.tau inc) = estar
          rw [h]
          exact hinc_star iD hiD1 hiDR hiDm' hcpos
      have hmτ' : (M.m (M.tau inc) : ℝ) < mD := hiDmin _ hτlt
      obtain ⟨s, hs, hs1, hs2⟩ :=
        exists_level hm1pos (x := (mD : ℝ)) (by exact_mod_cast hm1) (by exact_mod_cast hcap)
      set mbar : ℝ := (mdag : ℝ) / 2 ^ s with hmbar
      have hmbar0 : 0 < mbar := lt_of_lt_of_le hmD' hs1
      have hmbar_le : mbar ≤ mdag :=
        div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
      set jD := firstAtLeast M.m M.R mbar with hjD
      obtain ⟨hjD1, hjDR, hjDm, -⟩ := hlad.firstAtLeast_spec hmbar0 hmbar_le
      have hτj : M.tau inc < jD := by
        by_contra h
        have : (M.m jD : ℝ) ≤ M.m (M.tau inc) := by
          exact_mod_cast SeparatedAux.m_mono hv (not_lt.mp h) htauR
        linarith
      have hjJ : jD ∈ M.J (M.tau inc) := hlad.level_mem_J hs hτj
      have hjle : (M.m jD : ℝ) ≤ β * mbar + 1 :=
        hlad.firstAtLeast_le (le_trans (by exact_mod_cast hm1) hs1) hmbar_le
      have hjm : mD ≤ M.m jD := by exact_mod_cast hs1.trans hjDm
      have hL := prop2_ii hv hG htau1 hτj hjDR (hcertA jD hjD1 hjDR hjm)
      have hne' : estar ≠ M.ehat inc := fun h => hehat h.symm
      obtain ⟨-, h5b, h5c⟩ := lemma3 hv hG inc hinc hjJ hL hne'
      obtain ⟨h5a, -, -⟩ := lemma3 hv hG inc hinc hjJ hL hne'
      have hcc : M.stopVal inc (M.tau inc) ≤ M.Ccont (M.tau inc) jD estar :=
        WithTop.coe_le_coe.mp (h5b.trans h5c)
      have hmτj : M.m (M.tau inc) ≤ M.m jD := SeparatedAux.m_mono hv hτj.le hjDR
      have hS := SeparatedAux.regret_le hv estar (SeparatedAux.m_lt_T hv hjDR).le
      have hsplit : ∑ t ∈ Finset.range (M.m jD), M.call t
          = ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t
            + ∑ t ∈ Finset.Ico (M.m (M.tau inc)) (M.m jD), M.call t :=
        (Finset.sum_range_add_sum_Ico _ hmτj).symm
      unfold Ctot
      unfold Ccont at hcc
      have hβm : β * mbar ≤ β * (2 * mD) := mul_le_mul_of_nonneg_left hs2.le (by linarith)
      have h2 := mul_le_mul_of_nonneg_right
        (show (M.m jD : ℝ) ≤ 2 * β * mD + 1 by linarith) hc0
      linarith
    · -- `c_max = 0`: all costs vanish
      have h1 : ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t ≤ 0 :=
        Finset.sum_nonpos fun t ht =>
          (hv.call_le t ((Finset.mem_range.mp ht).trans (SeparatedAux.m_lt_T hv htauR))).trans hczero.symm.le
      have h2 : ∑ t ∈ Finset.Ico (M.m (M.tau inc)) M.T, M.c (M.ehat inc) t ≤ 0 :=
        Finset.sum_nonpos fun t ht => by
          have ht' := (Finset.mem_Ico.mp ht).2
          exact ((hv.c_le_call _ t ht').trans (hv.call_le t ht')).trans hczero.symm.le
      have h3 : 0 ≤ M.cBar estar := (SeparatedAux.c_mem hv estar hT le_rfl).1
      have h4 : (0 : ℝ) ≤ M.T * M.cBar estar := mul_nonneg (Nat.cast_nonneg _) h3
      unfold Ctot
      rw [← hczero, zero_mul]
      linarith

end FiniteModel

end CertifiedEnsembles
