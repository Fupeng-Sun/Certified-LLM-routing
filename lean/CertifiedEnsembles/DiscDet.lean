import CertifiedEnsembles.DiscModel

/-!
# Deterministic consequences of the event `𝒢_H` on the discounted stream

Properties (D), (L) and (C) of Lemma B.3, and the counterparts of Theorem 1, Lemmas 2 and 3,
Theorem 2, Lemmas A.3 and A.4 and Theorem 3 in the proof of Proposition B.1, for any checkpoints and
any choice of the incumbent. The probability of `𝒢_H` is bounded in `DiscProb.lean`.
-/

open Real Finset

namespace CertifiedEnsembles

/-- The function `u_H(m) = √(D/m) + 3D/m`. -/
noncomputable def uH (D m : ℝ) : ℝ := Real.sqrt (D / m) + 3 * D / m

/-- The counterpart of Lemma A.3, first claim. -/
theorem lemmaA3H_block {D : ℝ} (hD : 0 ≤ D) {m' m : ℕ} (h1 : 1 ≤ m') (h2 : m' ≤ m) :
    (m' : ℝ) / m * radH D (1 / 4) 1 m' ≤ uH D m := by
  unfold radH uH
  have hm' : (0 : ℝ) < m' := by exact_mod_cast h1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le h1 h2)
  have hle : (m' : ℝ) ≤ m := by exact_mod_cast h2
  have h0 : 0 ≤ (m' : ℝ) / m := by positivity
  have h01 : (m' : ℝ) / m ≤ 1 := by rw [div_le_one hm]; exact hle
  rw [mul_add]
  apply add_le_add
  · rw [show (m' : ℝ) / m = Real.sqrt (((m' : ℝ) / m) ^ 2) from (Real.sqrt_sq h0).symm,
      ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hDm : 0 ≤ D / m := by positivity
    have : ((m' : ℝ) / m) ^ 2 * (2 * (1 / 4) * D / m') = (m' / m) * (D / m) / 2 := by
      field_simp
      ring
    rw [this]
    have : (m' : ℝ) / m * (D / m) ≤ D / m := by
      calc (m' : ℝ) / m * (D / m) ≤ 1 * (D / m) := mul_le_mul_of_nonneg_right h01 hDm
        _ = D / m := one_mul _
    linarith
  · apply le_of_eq
    field_simp

/-- The counterpart of Lemma A.3, second claim. -/
theorem lemmaA3H_var {D σsq b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hσ0 : 0 ≤ σsq)
    (hσ : σsq ≤ b ^ 2 / 4) {m : ℕ} (h1 : 1 ≤ m) : radH D σsq b m ≤ b * uH D m := by
  unfold radH uH
  have hm : (0 : ℝ) < m := by exact_mod_cast h1
  rw [mul_add]
  apply add_le_add
  · rw [show b * Real.sqrt (D / m) = Real.sqrt (b ^ 2 * (D / m)) by
      rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]]
    apply Real.sqrt_le_sqrt
    have h2 : 2 * σsq ≤ b ^ 2 := by linarith [sq_nonneg b]
    have hDm : 0 ≤ D / m := by positivity
    calc 2 * σsq * D / m = (2 * σsq) * (D / m) := by ring
      _ ≤ b ^ 2 * (D / m) := mul_le_mul_of_nonneg_right h2 hDm
  · apply le_of_eq
    ring

theorem uH_antitone {D : ℝ} (hD : 0 ≤ D) {m m' : ℝ} (hm : 0 < m) (h : m ≤ m') :
    uH D m' ≤ uH D m := by
  unfold uH
  have h1 : D / m' ≤ D / m := div_le_div_of_nonneg_left hD hm h
  have h2 : 3 * D / m' ≤ 3 * D / m := div_le_div_of_nonneg_left (by linarith) hm h
  linarith [Real.sqrt_le_sqrt h1]

/-- `(1 - γ^m) H ≤ min{m, H}` (Bernoulli's inequality). -/
theorem one_sub_pow_mul_H_le {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (m : ℕ) :
    (1 - γ ^ m) * (1 / (1 - γ)) ≤ min (m : ℝ) (1 / (1 - γ)) := by
  have hpos : 0 < 1 - γ := by linarith
  apply le_min
  · have hb : 1 + (m : ℝ) * (-(1 - γ)) ≤ (1 + (-(1 - γ))) ^ m :=
      one_add_mul_le_pow (by linarith) m
    have hb' : 1 + (-(1 - γ)) = γ := by ring
    rw [hb'] at hb
    rw [mul_one_div, div_le_iff₀ hpos]
    linarith
  · have hH : 0 < 1 / (1 - γ) := by positivity
    linarith [mul_nonneg (pow_nonneg h0.le m) hH.le]

namespace DiscDetAux

/-- `(1 - y)^m ≤ 1 - m y / 2` for `0 ≤ y ≤ 1` and `m y ≤ 1`. -/
private theorem pow_le_one_sub_half {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ m : ℕ, (m : ℝ) * y ≤ 1 → (1 - y) ^ m ≤ 1 - m * y / 2
  | 0 => by intro _; simp
  | m + 1 => by
    intro h
    push_cast at h
    have hm : (m : ℝ) * y ≤ 1 := by linarith
    have ih := pow_le_one_sub_half hy0 hy1 m hm
    rw [pow_succ]
    have h1y : 0 ≤ 1 - y := by linarith
    have hmy : 0 ≤ 1 - (m : ℝ) * y := by linarith
    calc (1 - y) ^ m * (1 - y) ≤ (1 - m * y / 2) * (1 - y) := mul_le_mul_of_nonneg_right ih h1y
      _ ≤ 1 - ((m : ℕ) + 1 : ℕ) * y / 2 := by push_cast; linarith [mul_nonneg hy0 hmy]

private theorem radH_nonneg {D σsq b : ℝ} {m : ℕ} (hD : 0 ≤ D) (hb : 0 ≤ b) :
    0 ≤ radH D σsq b m := by
  unfold radH
  have := Real.sqrt_nonneg (2 * σsq * D / m)
  have : 0 ≤ 3 * b * D / m := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) hD)
    (Nat.cast_nonneg _)
  linarith

/-- The radius `rad_H` is nondecreasing in its variance argument. -/
private theorem radH_mono_var {D s₁ s₂ b : ℝ} {m : ℕ} (hD : 0 ≤ D) (h : s₁ ≤ s₂) :
    radH D s₁ b m ≤ radH D s₂ b m := by
  unfold radH
  have : 2 * s₁ * D / m ≤ 2 * s₂ * D / m := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) hD
  linarith [Real.sqrt_le_sqrt this]

private theorem uH_nonneg {D : ℝ} (hD : 0 ≤ D) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ uH D m := by
  unfold uH
  have := Real.sqrt_nonneg (D / m)
  have : 0 ≤ 3 * D / m := div_nonneg (by linarith) hm
  linarith

end DiscDetAux

open DiscDetAux

/-- `(1 - γ^m) H ≥ m/2` for `m ≤ H`. -/
theorem half_le_one_sub_pow_mul_H {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {m : ℕ}
    (hm : (m : ℝ) ≤ 1 / (1 - γ)) : (m : ℝ) / 2 ≤ (1 - γ ^ m) * (1 / (1 - γ)) := by
  have hpos : 0 < 1 - γ := by linarith
  have hmy : (m : ℝ) * (1 - γ) ≤ 1 := by rwa [le_div_iff₀ hpos] at hm
  have key := pow_le_one_sub_half (y := 1 - γ) hpos.le (by linarith) m hmy
  rw [sub_sub_cancel] at key
  rw [mul_one_div, le_div_iff₀ hpos]
  linarith

namespace DiscModel

variable {E : Type*} [Fintype E] [DecidableEq E] {M : DiscModel E}

/-! ### Auxiliary facts -/

section Aux

omit [Fintype E] [DecidableEq E]

private theorem H_pos (hv : M.Valid) : 0 < M.H := by
  unfold H
  have := hv.γ_lt_one
  apply div_pos one_pos
  linarith

private theorem m_mono (hv : M.Valid) {i j : ℕ} (hij : i ≤ j) (hjR : j ≤ M.R) :
    M.m i ≤ M.m j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact le_trans (ih (by omega)) (le_of_lt (hv.m_lt k (by omega)))

private theorem m_strict (hv : M.Valid) {i j : ℕ} (hij : i < j) (hjR : j ≤ M.R) :
    M.m i < M.m j :=
  lt_of_lt_of_le (hv.m_lt i (by omega)) (m_mono hv (by omega) hjR)

private theorem m_pos (hv : M.Valid) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) : 0 < M.m i := by
  have := m_strict hv (i := 0) (j := i) (by omega) hiR
  rw [hv.m_zero] at this
  exact this

private theorem gpow_nonneg (hv : M.Valid) (n : ℕ) : 0 ≤ M.γ ^ n := pow_nonneg hv.γ_pos.le n

private theorem gpow_le_one (hv : M.Valid) (n : ℕ) : M.γ ^ n ≤ 1 :=
  pow_le_one₀ hv.γ_pos.le hv.γ_lt_one.le

private theorem gpow_anti (hv : M.Valid) {a b : ℕ} (h : a ≤ b) : M.γ ^ b ≤ M.γ ^ a :=
  pow_le_pow_of_le_one hv.γ_pos.le hv.γ_lt_one.le h

private theorem geom_H (hv : M.Valid) (n : ℕ) :
    ∑ t ∈ Finset.range n, M.γ ^ t = (1 - M.γ ^ n) * M.H := by
  have hne : M.γ ≠ 1 := ne_of_lt hv.γ_lt_one
  rw [geom_sum_eq hne n]
  unfold H
  have h1 : M.γ - 1 ≠ 0 := sub_ne_zero.mpr hne
  have h2 : 1 - M.γ ≠ 0 := by
    intro h
    apply hne
    linarith
  field_simp
  ring

private theorem explore_le (hv : M.Valid) (n : ℕ) :
    ∑ t ∈ Finset.range n, M.γ ^ t * M.call t ≤ (1 - M.γ ^ n) * M.H * M.cmax := by
  calc ∑ t ∈ Finset.range n, M.γ ^ t * M.call t
      ≤ ∑ t ∈ Finset.range n, M.γ ^ t * M.cmax := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hv.call_le t) (gpow_nonneg hv t)
    _ = (∑ t ∈ Finset.range n, M.γ ^ t) * M.cmax := by rw [Finset.sum_mul]
    _ = (1 - M.γ ^ n) * M.H * M.cmax := by rw [geom_H hv]

private theorem G_nonneg (hv : M.Valid) (a b : ℕ) : 0 ≤ M.G a b := by
  unfold G
  exact mul_nonneg (mul_nonneg (gpow_nonneg hv a) (by linarith [gpow_le_one hv (b - a)]))
    (H_pos hv).le

private theorem G_identity {a b : ℕ} (hab : a ≤ b) :
    (1 - M.γ ^ a) * M.H + M.G a b = (1 - M.γ ^ b) * M.H := by
  unfold G
  have : M.γ ^ b = M.γ ^ a * M.γ ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
  rw [this]
  ring

/-- If the deployment cost of `e'` exceeds that of `e` by at most `X`, then
`J_γ(n, e') - H c(e) ≤ c_max (1 - γ^n) H + X`. -/
private theorem Jgam_sub_le (hv : M.Valid) (n : ℕ) (e' e : E) (X : ℝ)
    (h : M.γ ^ n * M.H * M.cμ e' ≤ M.γ ^ n * M.H * M.cμ e + X) :
    M.Jgam n e' - M.H * M.cμ e ≤ M.cmax * (1 - M.γ ^ n) * M.H + X := by
  unfold Jgam
  have h1 := explore_le hv n
  have h2 : 0 ≤ (1 - M.γ ^ n) * M.H * M.cμ e :=
    mul_nonneg (mul_nonneg (by linarith [gpow_le_one hv n]) (H_pos hv).le) (hv.cμ_mem e).1
  linarith

private theorem a_mem (hv : M.Valid) (e : E) (t : ℕ) : 0 ≤ M.a e t ∧ M.a e t ≤ 1 := by
  rcases hv.a_bin e t with h | h <;> rw [h] <;> norm_num

private theorem aHat_mem (hv : M.Valid) {i : ℕ} (hi : 0 < M.m i) (e : E) :
    0 ≤ M.aHat i e ∧ M.aHat i e ≤ 1 :=
  avg_mem_Icc hi (fun t _ => a_mem hv e t)

private theorem aHat_split (hv : M.Valid) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjR : j ≤ M.R)
    (e : E) :
    M.aHat j e = (M.m i : ℝ) / M.m j * M.aHat i e
      + ((M.m j : ℝ) - M.m i) / M.m j * M.aBlock i j e := by
  have h1 : 0 < M.m i := m_pos hv hi (by omega)
  have h2 : M.m i < M.m j := m_strict hv hij hjR
  have := avg_split (f := M.a e) h1 h2
  simp only [Nat.cast_zero, sub_zero] at this
  exact this

end Aux

/-- The continuation value is at most the value of every qualifying switch. -/
private theorem Cont_le_contVal (inc : ℕ → E) {i j : ℕ} {e : E} (he : M.inL i j e)
    (hne : e ≠ inc i) : M.Cont inc i j ≤ ((M.contVal i j e : ℝ) : WithTop ℝ) := by
  classical
  unfold Cont
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hne⟩)

theorem Good.goodAgree (hG : M.Good) : M.GoodAgree := by
  intro i hi hiR e
  exact (hG.1 i hi hiR e).1

theorem certified_triv (hv : M.Valid) (i : ℕ) : M.certified i M.triv := by
  unfold certified aLow
  rw [if_pos rfl]
  exact hv.α_lt_one.le

theorem exists_isIncumbent (hv : M.Valid) : ∃ inc : ℕ → E, M.IsIncumbent inc := by
  classical
  have h : ∀ i, ∃ e, M.certified i e ∧ ∀ e', M.certified i e' → M.cUp i e ≤ M.cUp i e' := by
    intro i
    obtain ⟨e, he, hmin⟩ := (Finset.univ.filter (fun e => M.certified i e)).exists_min_image
      (M.cUp i) ⟨M.triv, by simp [certified_triv hv i]⟩
    exact ⟨e, (Finset.mem_filter.mp he).2, fun e' he' => hmin e' (by simp [he'])⟩
  choose inc hinc using h
  exact ⟨inc, fun i _ _ => hinc i⟩

theorem tau_spec (hv : M.Valid) (inc : ℕ → E) :
    1 ≤ M.tau inc ∧ M.tau inc ≤ M.R ∧ (M.J (M.tau inc) = ∅ ∨ M.stopRule inc (M.tau inc)) ∧
      ∀ i, 1 ≤ i → i < M.tau inc → M.J i ≠ ∅ ∧ ¬ M.stopRule inc i := by
  classical
  have hJR : M.J M.R = ∅ := by
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    have := hv.J_sub M.R j hj
    omega
  have h : ∃ i, 1 ≤ i ∧ i ≤ M.R ∧ (M.J i = ∅ ∨ M.stopRule inc i) :=
    ⟨M.R, hv.one_le_R, le_rfl, Or.inl hJR⟩
  unfold tau
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨h1, h2, h3, fun i hi hlt => ?_⟩
  have := Nat.find_min h hlt
  have hiR : i ≤ M.R := by omega
  constructor
  · intro hJ
    exact this ⟨hi, hiR, Or.inl hJ⟩
  · intro hs
    exact this ⟨hi, hiR, Or.inr hs⟩

/-- **Lemma B.3 (D)**, agreement part, on `𝒢_H^a`. -/
theorem propD_agree (hv : M.Valid) (hG : M.GoodAgree) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R)
    (e : E) : M.aLow i e ≤ M.aμ e := by
  unfold aLow
  split_ifs with h
  · rw [h, hv.aμ_triv]
  · have := (abs_le.mp (hG i hi hiR e)).2
    apply max_le
    · linarith
    · exact (hv.aμ_mem e).1

/-- **Lemma B.3 (D)**, cost and overhead part. -/
theorem propD_cost (hv : M.Valid) (hG : M.Good) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) (e : E) :
    M.cLow i e ≤ M.cμ e ∧ M.cμ e ≤ M.cUp i e ∧ M.oLow i e ≤ M.oμ e := by
  obtain ⟨-, hc, ho⟩ := hG.1 i hi hiR e
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  obtain ⟨ho1, ho2⟩ := abs_le.mp ho
  exact ⟨max_le (by linarith) (hv.cμ_mem e).1, le_min (by linarith) (hv.cμ_mem e).2,
    max_le (by linarith) (hv.oμ_mem e).1⟩

/-- **Lemma B.3 (L)**: `𝓒_j ⊆ 𝓛_{i,j}`. -/
theorem propL (hv : M.Valid) (hG : M.Good) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjR : j ≤ M.R)
    {e : E} (he : M.certified j e) : M.inL i j e := by
  by_cases htriv : e = M.triv
  · exact Or.inl htriv
  right
  have hmi : 0 < M.m i := m_pos hv hi (by omega)
  have hmij : M.m i < M.m j := m_strict hv hij hjR
  have hmj : 0 < M.m j := lt_trans hmi hmij
  have hmj' : (0 : ℝ) < M.m j := by exact_mod_cast hmj
  have hmij' : (M.m i : ℝ) < M.m j := by exact_mod_cast hmij
  have hsplit := aHat_split hv hi hij hjR e
  obtain ⟨hab0, hab1⟩ : 0 ≤ M.aBlock i j e ∧ M.aBlock i j e ≤ 1 :=
    avg_mem_Icc hmij (fun t _ => a_mem hv e t)
  have hgi := (hG.1 i hi (by omega) e).1
  have hgb := hG.2 i j hi hij hjR e
  have hdiff : M.aHat j e - M.aHat i e
      = ((M.m j : ℝ) - M.m i) / M.m j * (M.aBlock i j e - M.aHat i e) := by
    rw [hsplit]
    field_simp
    ring
  have hw0 : 0 ≤ ((M.m j : ℝ) - M.m i) / M.m j := div_nonneg (by linarith) hmj'.le
  have hblk : |M.aBlock i j e - M.aHat i e|
      ≤ M.radA i e + radH M.D (1 / 4) 1 (M.m j - M.m i) := by
    have e1 : M.aBlock i j e - M.aHat i e
        = (M.aBlock i j e - M.aμ e) + (M.aμ e - M.aHat i e) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (M.aμ e)]
    linarith
  have hrA : |M.aHat j e - M.aHat i e| ≤ M.rA i j e := by
    rw [hdiff, abs_mul, abs_of_nonneg hw0]
    unfold rA
    exact mul_le_mul_of_nonneg_left hblk hw0
  obtain ⟨hr1, hr2⟩ := abs_le.mp hrA
  have hmem : M.aHat j e ∈ Set.Icc (M.Ilo i j e) (M.Ihi i j e) := by
    unfold Ilo Ihi
    rw [if_neg htriv, if_neg htriv]
    constructor
    · apply max_le
      · have h1 : 0 ≤ ((M.m j : ℝ) - M.m i) / M.m j * M.aBlock i j e := mul_nonneg hw0 hab0
        have h2 : (M.m i : ℝ) * M.aHat i e / M.m j = (M.m i : ℝ) / M.m j * M.aHat i e := by ring
        rw [hsplit, h2]
        linarith
      · apply max_le
        · linarith
        · exact (aHat_mem hv hmj e).1
    · apply le_min
      · have h1 : ((M.m j : ℝ) - M.m i) / M.m j * M.aBlock i j e
            ≤ ((M.m j : ℝ) - M.m i) / M.m j := by
          calc ((M.m j : ℝ) - M.m i) / M.m j * M.aBlock i j e
              ≤ ((M.m j : ℝ) - M.m i) / M.m j * 1 := mul_le_mul_of_nonneg_left hab1 hw0
            _ = ((M.m j : ℝ) - M.m i) / M.m j := mul_one _
        have h2 : ((M.m i : ℝ) * M.aHat i e + ((M.m j : ℝ) - M.m i)) / M.m j
            = (M.m i : ℝ) / M.m j * M.aHat i e + ((M.m j : ℝ) - M.m i) / M.m j := by ring
        rw [hsplit, h2]
        linarith
      · apply le_min
        · linarith
        · exact (aHat_mem hv hmj e).2
  refine ⟨hmem.1.trans hmem.2, ?_⟩
  have hbdd : BddAbove (M.aLowQ j '' Set.Icc (M.Ilo i j e) (M.Ihi i j e)) := by
    refine ⟨1, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    unfold aLowQ
    apply max_le _ zero_le_one
    have hq1 : q ≤ 1 := by
      have := hq.2
      unfold Ihi at this
      rw [if_neg htriv] at this
      exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
    have : 0 ≤ radH M.D (q * (1 - q)) 1 (M.m j) := radH_nonneg hv.D_nonneg zero_le_one
    linarith
  have hlow : M.aLowQ j (M.aHat j e) = M.aLow j e := by
    unfold aLowQ aLow radA varA
    rw [if_neg htriv]
  calc M.α ≤ M.aLow j e := he
    _ = M.aLowQ j (M.aHat j e) := hlow.symm
    _ ≤ _ := le_csSup hbdd ⟨_, hmem, rfl⟩

/-- **Lemma B.3 (C)**. -/
theorem propC (hv : M.Valid) (hG : M.Good) (inc : ℕ → E) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjR : j ≤ M.R) {e : E} (he : M.inL i j e) (hne : e ≠ inc i) :
    M.Cont inc i j ≤ ((M.Ccont i j e : ℝ) : WithTop ℝ) := by
  refine (Cont_le_contVal inc he hne).trans ?_
  rw [WithTop.coe_le_coe]
  obtain ⟨h1, -, h3⟩ := propD_cost hv hG hi (by omega) e
  unfold contVal Ccont
  have hA : 0 ≤ M.γ ^ M.m i * M.H := mul_nonneg (gpow_nonneg hv _) (H_pos hv).le
  have hB := G_nonneg hv (M.m i) (M.m j)
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h3 hB)

/-- **Proposition B.1, agreement.** On `𝒢_H^a`, `a(ê) ≥ α`, and the expected discounted agreement
given the information at the time of commitment is at least `α`. -/
theorem agreement (hv : M.Valid) (hG : M.GoodAgree) (inc : ℕ → E) (hinc : M.IsIncumbent inc) :
    M.α ≤ M.aμ (M.ehat inc) ∧ M.α ≤ M.expAgr inc := by
  obtain ⟨h1, h2, -, -⟩ := tau_spec hv inc
  have hcert := (hinc (M.tau inc) h1 h2).1
  have ha : M.α ≤ M.aμ (M.ehat inc) := hcert.trans (propD_agree hv hG h1 h2 _)
  refine ⟨ha, ?_⟩
  unfold expAgr
  have g0 := gpow_nonneg hv (M.m (M.tau inc))
  have g1 := gpow_le_one hv (M.m (M.tau inc))
  have hα := hv.α_lt_one
  linarith [mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr hα.le),
    mul_nonneg g0 (sub_nonneg.mpr ha)]

/-- **Proposition B.1, Lemma 2**: `m_τ ≤ m_R`, and the discounted cost of the exploration is at
most `(1 - γ^{m_τ}) H c_max ≤ min{m_τ, H} c_max`. -/
theorem lemma2 (hv : M.Valid) (inc : ℕ → E) :
    M.m (M.tau inc) ≤ M.m M.R ∧
      ∑ t ∈ Finset.range (M.m (M.tau inc)), M.γ ^ t * M.call t
        ≤ (1 - M.γ ^ M.m (M.tau inc)) * M.H * M.cmax ∧
      (1 - M.γ ^ M.m (M.tau inc)) * M.H * M.cmax ≤ min (M.m (M.tau inc) : ℝ) M.H * M.cmax := by
  obtain ⟨-, h2, -, -⟩ := tau_spec hv inc
  refine ⟨m_mono hv h2 le_rfl, explore_le hv _, ?_⟩
  apply mul_le_mul_of_nonneg_right _ hv.cmax_nonneg
  exact one_sub_pow_mul_H_le hv.γ_pos hv.γ_lt_one _

/-- **Proposition B.1, Lemma 3.** -/
theorem lemma3 (hv : M.Valid) (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) {j : ℕ}
    (hj : j ∈ M.J (M.tau inc)) {e : E} (he : M.inL (M.tau inc) j e) (hne : e ≠ M.ehat inc) :
    M.γ ^ M.m (M.tau inc) * M.H * M.cμ (M.ehat inc) ≤ M.stopVal inc (M.tau inc) ∧
      ((M.stopVal inc (M.tau inc) : ℝ) : WithTop ℝ) ≤ M.Cont inc (M.tau inc) j ∧
      M.Cont inc (M.tau inc) j ≤ ((M.Ccont (M.tau inc) j e : ℝ) : WithTop ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := tau_spec hv inc
  obtain ⟨hlt, hjR⟩ := hv.J_sub _ _ hj
  refine ⟨?_, ?_, propC hv hG inc h1 hlt hjR he hne⟩
  · unfold stopVal
    exact mul_le_mul_of_nonneg_left (propD_cost hv hG h1 h2 _).2.1
      (mul_nonneg (gpow_nonneg hv _) (H_pos hv).le)
  · rcases h3 with h3 | h3
    · rw [h3] at hj
      simp at hj
    · exact h3 j hj

/-- The margin `Γ_H = 2 rad_H(1/4, 1; m†)`. -/
noncomputable def GammaH (M : DiscModel E) (mdag : ℕ) : ℝ := 2 * radH M.D (1 / 4) 1 mdag

/-- The core of Theorem 2: the minimality of `e†` is not needed. -/
private theorem thm2_core (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ}
    (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (edag : E)
    (hdag : M.α + M.GammaH mdag ≤ M.aμ edag) :
    M.Jalg inc - M.H * M.cμ edag
      ≤ M.cmax * (1 - M.γ ^ mdag) * M.H
        + 2 * M.γ ^ mdag * M.H * radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
  obtain ⟨hR1, -, -, -, hmR, -⟩ := hlad.basic
  have hm1 := hlad.one_le_m1
  have hm1d := hlad.m1_le
  obtain ⟨hτ1, hτR, -, -⟩ := tau_spec hv inc
  have hHpos := H_pos hv
  -- `e†` is certified at the last checkpoint
  have hcertR : M.certified M.R edag := by
    by_cases ht : edag = M.triv
    · rw [ht]
      exact certified_triv hv _
    · unfold certified aLow
      rw [if_neg ht]
      obtain ⟨hg, -, -⟩ := hG.1 M.R hR1 le_rfl edag
      have hvar : M.radA M.R edag ≤ radH M.D (1 / 4) 1 mdag := by
        unfold radA varA
        rw [hmR]
        apply radH_mono_var hv.D_nonneg
        linarith [sq_nonneg (M.aHat M.R edag - 1 / 2)]
      unfold GammaH at hdag
      have := (abs_le.mp hg).1
      exact le_trans (by linarith) (le_max_left _ _)
  have hrad0 : 0 ≤ radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := radH_nonneg hv.D_nonneg hv.cmax_nonneg
  have hRHS2 : 0 ≤ 2 * M.γ ^ mdag * M.H * radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
    have := gpow_nonneg hv mdag
    positivity
  have hmτ : M.m (M.tau inc) ≤ mdag := hmR ▸ m_mono hv hτR le_rfl
  rcases lt_or_eq_of_le hτR with hlt | heq
  · -- `τ < R`
    have hg : M.γ ^ mdag ≤ M.γ ^ M.m (M.tau inc) := gpow_anti hv hmτ
    have hcH : 0 ≤ M.cmax * M.H := mul_nonneg hv.cmax_nonneg hHpos.le
    by_cases hed : M.ehat inc = edag
    · have := Jgam_sub_le hv (M.m (M.tau inc)) (M.ehat inc) edag 0 (by rw [hed]; linarith)
      unfold Jalg
      have := mul_le_mul_of_nonneg_left hg hcH
      linarith
    · have hRJ : M.R ∈ M.J (M.tau inc) := hlad.R_mem_J hlt
      have hL : M.inL (M.tau inc) M.R edag := propL hv hG hτ1 hlt le_rfl hcertR
      obtain ⟨l1, l2, l3⟩ := lemma3 hv hG inc hinc hRJ hL (Ne.symm hed)
      have hle : M.γ ^ M.m (M.tau inc) * M.H * M.cμ (M.ehat inc)
          ≤ M.Ccont (M.tau inc) M.R edag := l1.trans (WithTop.coe_le_coe.mp (l2.trans l3))
      unfold Ccont at hle
      have hJ := Jgam_sub_le hv _ _ _ _ hle
      unfold Jalg
      have hG0 := G_nonneg hv (M.m (M.tau inc)) (M.m M.R)
      have ho := (hv.oμ_mem edag).2
      have hid := G_identity (M := M) (m_mono hv hτR le_rfl)
      rw [hmR] at hid
      have : M.G (M.m (M.tau inc)) (M.m M.R) * M.oμ edag
          ≤ M.G (M.m (M.tau inc)) (M.m M.R) * M.cmax := mul_le_mul_of_nonneg_left ho hG0
      rw [hmR] at this hJ
      have h3 : M.cmax * ((1 - M.γ ^ M.m (M.tau inc)) * M.H + M.G (M.m (M.tau inc)) mdag)
          = M.cmax * ((1 - M.γ ^ mdag) * M.H) := by rw [hid]
      linarith
  · -- `τ = R`
    have hτm : M.m (M.tau inc) = mdag := by rw [heq, hmR]
    have hmR0 : 0 < M.m M.R := by rw [hmR]; omega
    obtain ⟨-, hmin⟩ := hinc M.R hR1 le_rfl
    have h1 : M.cUp M.R (M.ehat inc) ≤ M.cUp M.R edag := by
      unfold ehat
      rw [heq]
      exact hmin edag hcertR
    have h2 : M.cμ (M.ehat inc) ≤ M.cUp M.R (M.ehat inc) := (propD_cost hv hG hR1 le_rfl _).2.1
    obtain ⟨-, hgc, -⟩ := hG.1 M.R hR1 le_rfl edag
    have hc2 := (abs_le.mp hgc).2
    have hvarC : M.radC M.R edag ≤ radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
      unfold radC varC
      rw [← hmR]
      apply radH_mono_var hv.D_nonneg
      have := svar_le_of_mem_Icc (f := M.c edag) (lo := 0) (hi := M.m M.R) (l := 0) (u := M.cmax)
        hmR0 (fun t _ => ⟨hv.c_nonneg edag t, (hv.c_le_call edag t).trans (hv.call_le t)⟩)
      simpa using this
    have hcUp : M.cUp M.R edag ≤ M.cμ edag + 2 * radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
      unfold cUp
      refine (min_le_left _ _).trans ?_
      have := (abs_le.mp hgc).1
      linarith
    have hle : M.γ ^ M.m (M.tau inc) * M.H * M.cμ (M.ehat inc)
        ≤ M.γ ^ M.m (M.tau inc) * M.H * M.cμ edag
          + 2 * M.γ ^ mdag * M.H * radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
      rw [hτm]
      have hA : 0 ≤ M.γ ^ mdag * M.H := mul_nonneg (gpow_nonneg hv _) hHpos.le
      have := mul_le_mul_of_nonneg_left (h2.trans (h1.trans hcUp)) hA
      linarith
    have hJ := Jgam_sub_le hv _ _ _ _ hle
    unfold Jalg
    rw [hτm] at hJ ⊢
    exact hJ

/-- **Proposition B.1, Theorem 2**, first inequality. -/
theorem thm2_det (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (edag : E)
    (hdag : M.α + M.GammaH mdag ≤ M.aμ edag)
    (hdagmin : ∀ e, M.α + M.GammaH mdag ≤ M.aμ e → M.cμ edag ≤ M.cμ e) :
    M.Jalg inc - M.H * M.cμ edag
      ≤ M.cmax * (1 - M.γ ^ mdag) * M.H
        + 2 * M.γ ^ mdag * M.H * radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
  exact thm2_core hv hlad hG inc hinc edag hdag

/-- **Proposition B.1, Theorem 2**, last sentence. -/
theorem thm2_reg (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (estar : E)
    (hstar_min : ∀ e, M.α ≤ M.aμ e → M.cμ estar ≤ M.cμ e)
    (hmargin : M.α + M.GammaH mdag ≤ M.aμ estar) :
    M.Jalg inc - M.H * M.cμ estar
      ≤ M.cmax * (1 - M.γ ^ mdag) * M.H
        + 2 * M.γ ^ mdag * M.H * radH M.D (M.cmax ^ 2 / 4) M.cmax mdag := by
  have hΓ : 0 ≤ M.GammaH mdag := by
    unfold GammaH
    have := radH_nonneg (σsq := 1 / 4) (m := mdag) hv.D_nonneg zero_le_one
    linarith
  exact thm2_det hv hlad hG inc hinc estar hmargin
    (fun e he => hstar_min e (le_trans (by linarith) he))

/-- **Proposition B.1, Theorem 2**, explicit rate for `m† = ⌈λ (H² D)^{1/3}⌉`. -/
theorem thm2_rate {γ D lam cmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD : 0 < D) (hlam : 0 < lam)
    (hc : 0 ≤ cmax) (hcap1 : 1 ≤ capOf lam (1 / (1 - γ)) D) :
    cmax * (1 - γ ^ capOf lam (1 / (1 - γ)) D) * (1 / (1 - γ))
        + 2 * γ ^ capOf lam (1 / (1 - γ)) D * (1 / (1 - γ))
          * radH D (cmax ^ 2 / 4) cmax (capOf lam (1 / (1 - γ)) D)
      ≤ cmax * ((lam + Real.sqrt (2 / lam)) * ((1 / (1 - γ)) ^ 2 * D) ^ ((1 : ℝ) / 3)
          + 6 / lam * ((1 / (1 - γ)) * D ^ 2) ^ ((1 : ℝ) / 3) + 1) := by
  have hHpos : 0 < 1 / (1 - γ) := by apply div_pos one_pos; linarith
  have hexp := one_sub_pow_mul_H_le hγ0 hγ1 (capOf lam (1 / (1 - γ)) D)
  have hmd_le : (capOf lam (1 / (1 - γ)) D : ℝ)
      ≤ lam * ((1 / (1 - γ)) ^ 2 * D) ^ ((1 : ℝ) / 3) + 1 := capOf_le hlam.le hHpos.le hD.le
  have hmd_ge : lam * ((1 / (1 - γ)) ^ 2 * D) ^ ((1 : ℝ) / 3) ≤ (capOf lam (1 / (1 - γ)) D : ℝ) :=
    Nat.le_ceil _
  have hg1 : γ ^ capOf lam (1 / (1 - γ)) D ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
  have hg0 : 0 ≤ γ ^ capOf lam (1 / (1 - γ)) D := pow_nonneg hγ0.le _
  generalize capOf lam (1 / (1 - γ)) D = md at hcap1 hexp hmd_le hmd_ge hg1 hg0 ⊢
  generalize 1 / (1 - γ) = H at hHpos hexp hmd_le hmd_ge hg1 hg0 ⊢
  generalize γ ^ md = g at hexp hg1 hg0 ⊢
  have hmdpos : (0 : ℝ) < md := by exact_mod_cast hcap1
  set X := (H ^ 2 * D) ^ ((1 : ℝ) / 3) with hX
  set Y := (H * D ^ 2) ^ ((1 : ℝ) / 3) with hY
  have hXpos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by positivity) _
  have hX3 : X ^ 3 = H ^ 2 * D := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hXY : X * Y = H * D := by
    rw [hX, hY, ← Real.mul_rpow (by positivity) (by positivity)]
    rw [show H ^ 2 * D * (H * D ^ 2) = (H * D) ^ (3 : ℕ) by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hrad : radH D (cmax ^ 2 / 4) cmax md
      = cmax * Real.sqrt (D / (2 * md)) + 3 * cmax * D / md := by
    unfold radH
    congr 1
    rw [show 2 * (cmax ^ 2 / 4) * D / md = cmax ^ 2 * (D / (2 * md)) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have hlamX : 0 < lam * X := mul_pos hlam hXpos
  -- the square-root term
  have hs : 2 * H * Real.sqrt (D / (2 * md)) ≤ Real.sqrt (2 / lam) * X := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have e1 : 2 ^ 2 * H ^ 2 * (D / (2 * md)) = 2 * X ^ 3 / md := by
      rw [hX3]; field_simp
    have e2 : 2 / lam * X ^ 2 = 2 * X ^ 3 / (lam * X) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) hlamX hmd_ge
  -- the linear term
  have ht : H * D / md ≤ Y / lam := by
    rw [← hXY]
    have e2 : Y / lam = X * Y / (lam * X) := by field_simp
    rw [e2]
    exact div_le_div_of_nonneg_left (by positivity) hlamX hmd_ge
  have hrad0 : 0 ≤ radH D (cmax ^ 2 / 4) cmax md := by
    unfold radH
    have := Real.sqrt_nonneg (2 * (cmax ^ 2 / 4) * D / md)
    have : 0 ≤ 3 * cmax * D / md := by positivity
    linarith
  have hexp' : (1 - g) * H ≤ md := hexp.trans (min_le_left _ _)
  have step1 : cmax * (1 - g) * H ≤ cmax * (lam * X + 1) := by
    have := mul_le_mul_of_nonneg_left (hexp'.trans hmd_le) hc
    linarith
  have step2 : 2 * g * H * radH D (cmax ^ 2 / 4) cmax md
      ≤ 2 * H * radH D (cmax ^ 2 / 4) cmax md := by
    have : 0 ≤ 2 * H * radH D (cmax ^ 2 / 4) cmax md := by positivity
    linarith [mul_nonneg (sub_nonneg.mpr hg1) this]
  have step3 : 2 * H * radH D (cmax ^ 2 / 4) cmax md
      ≤ cmax * (Real.sqrt (2 / lam) * X) + cmax * (6 * (Y / lam)) := by
    rw [hrad]
    have a1 := mul_le_mul_of_nonneg_left hs hc
    have a2 := mul_le_mul_of_nonneg_left ht hc
    have : 2 * H * (cmax * Real.sqrt (D / (2 * md)) + 3 * cmax * D / md)
        = cmax * (2 * H * Real.sqrt (D / (2 * md))) + 6 * (cmax * (H * D / md)) := by ring
    rw [this]
    linarith
  have : cmax * ((lam + Real.sqrt (2 / lam)) * X + 6 / lam * Y + 1)
      = cmax * (lam * X + 1) + (cmax * (Real.sqrt (2 / lam) * X) + cmax * (6 * (Y / lam))) := by
    ring
  rw [this]
  linarith

/-- **Proposition B.1, Lemma A.4**: on `𝒢_H`, every `mm ≥ 1`, every checkpoint `i` with
`m_i ≥ mm`, every later checkpoint `j` and every ensemble satisfy the bounds of the proof of
Proposition B.1, with `u = u_H(mm)`. -/
theorem lemmaA4 (hv : M.Valid) (hG : M.Good) {mm : ℕ} (hmm : 1 ≤ mm) {i : ℕ} (hi : 1 ≤ i)
    (hiR : i ≤ M.R) (him : mm ≤ M.m i) (e : E) :
    M.aHat i e ≤ M.aμ e + uH M.D mm ∧
    M.aμ e - 2 * uH M.D mm ≤ M.aLow i e ∧
    M.cUp i e ≤ M.cμ e + 2 * M.cmax * uH M.D mm ∧
    M.cμ e - 2 * M.cmax * uH M.D mm ≤ M.cLow i e ∧
    M.cμ e ≤ M.cUp i e ∧
    ∀ j, i < j → j ≤ M.R →
      ∀ q ∈ Set.Icc (M.Ilo i j e) (M.Ihi i j e), q ≤ M.aμ e + 3 * uH M.D mm := by
  have hD := hv.D_nonneg
  have hmi : 0 < M.m i := m_pos hv hi hiR
  have hmm' : (0 : ℝ) < mm := by exact_mod_cast hmm
  have hu0 : 0 ≤ uH M.D mm := uH_nonneg hD hmm'.le
  have huanti : ∀ k : ℕ, mm ≤ k → uH M.D k ≤ uH M.D mm :=
    fun k hk => uH_antitone hD hmm' (by exact_mod_cast hk)
  obtain ⟨ha0, ha1⟩ := aHat_mem hv hmi e
  have hradA : M.radA i e ≤ uH M.D mm := by
    unfold radA varA
    have := lemmaA3H_var (b := 1) (σsq := M.aHat i e * (1 - M.aHat i e)) hD zero_le_one
      (mul_nonneg ha0 (by linarith)) (by linarith [sq_nonneg (M.aHat i e - 1 / 2)])
      (m := M.m i) hmi
    linarith [huanti (M.m i) him]
  have hradC : M.radC i e ≤ M.cmax * uH M.D mm := by
    unfold radC varC
    have hvar := svar_le_of_mem_Icc (f := M.c e) (lo := 0) (hi := M.m i) (l := 0) (u := M.cmax)
      hmi (fun t _ => ⟨hv.c_nonneg e t, (hv.c_le_call e t).trans (hv.call_le t)⟩)
    have hvar0 := svar_nonneg (M.c e) hmi
    have := lemmaA3H_var hD hv.cmax_nonneg hvar0 (by simpa using hvar) hmi
    exact this.trans (mul_le_mul_of_nonneg_left (huanti _ him) hv.cmax_nonneg)
  obtain ⟨hga, hgc, -⟩ := hG.1 i hi hiR e
  obtain ⟨hga1, hga2⟩ := abs_le.mp hga
  obtain ⟨hgc1, hgc2⟩ := abs_le.mp hgc
  have haHat : M.aHat i e ≤ M.aμ e + uH M.D mm := by linarith
  refine ⟨haHat, ?_, ?_, ?_, (propD_cost hv hG hi hiR e).2.1, ?_⟩
  · unfold aLow
    split_ifs with ht
    · rw [ht, hv.aμ_triv]
      linarith
    · exact le_trans (by linarith) (le_max_left _ _)
  · unfold cUp
    exact (min_le_left _ _).trans (by linarith)
  · unfold cLow
    exact le_trans (by linarith) (le_max_left _ _)
  · intro j hij hjR q hq
    by_cases ht : e = M.triv
    · have hq2 := hq.2
      unfold Ihi at hq2
      rw [if_pos ht] at hq2
      have : M.aμ e = 1 := by rw [ht, hv.aμ_triv]
      linarith
    · have hq2 := hq.2
      unfold Ihi at hq2
      rw [if_neg ht] at hq2
      have hq3 : q ≤ M.aHat i e + M.rA i j e :=
        hq2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hmij : M.m i < M.m j := m_strict hv hij hjR
      have hmj' : (0 : ℝ) < M.m j := by exact_mod_cast (lt_trans hmi hmij)
      have hmij' : (M.m i : ℝ) < M.m j := by exact_mod_cast hmij
      have hrA : M.rA i j e ≤ 2 * uH M.D mm := by
        unfold rA
        have hw0 : 0 ≤ ((M.m j : ℝ) - M.m i) / M.m j := div_nonneg (by linarith) hmj'.le
        have hw1 : ((M.m j : ℝ) - M.m i) / M.m j ≤ 1 := by
          rw [div_le_one hmj']
          have : (0 : ℝ) ≤ M.m i := Nat.cast_nonneg _
          linarith
        have hblock : ((M.m j : ℝ) - M.m i) / M.m j * radH M.D (1 / 4) 1 (M.m j - M.m i)
            ≤ uH M.D (M.m j) := by
          have := lemmaA3H_block hD (m' := M.m j - M.m i) (m := M.m j) (by omega) (by omega)
          rwa [Nat.cast_sub hmij.le] at this
        have hradA0 : 0 ≤ M.radA i e := radH_nonneg hD zero_le_one
        have h1 := huanti (M.m j) (by omega)
        have h2 : ((M.m j : ℝ) - M.m i) / M.m j * M.radA i e ≤ M.radA i e := by
          calc ((M.m j : ℝ) - M.m i) / M.m j * M.radA i e ≤ 1 * M.radA i e :=
                mul_le_mul_of_nonneg_right hw1 hradA0
            _ = M.radA i e := one_mul _
        rw [mul_add]
        linarith
      linarith

/-- **Proposition B.1, Theorem 3**: on `𝒢_H`, with the checkpoints of Section 4.3 and an instance
separated with margin `Δ ∈ (0, 1]` (with `α` in place of `α_R`), if `m₁ ≤ m_Δ ≤ m†` for
`m_Δ = ⌈100 D/Δ²⌉`, then the algorithm stops at or before the first checkpoint at or beyond
`m_Δ`, `m_τ ≤ β m_Δ + 1` and `Reg_γ ≤ c_max (2β m_Δ + 1)`. -/
theorem thm3_det (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (estar : E)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hstar_min : ∀ e, M.α ≤ M.aμ e → M.cμ estar ≤ M.cμ e)
    (hsep_star : M.α + Δ ≤ M.aμ estar)
    (hsep : ∀ e, e ≠ estar → M.aμ e ≤ M.α - Δ ∨ M.cμ estar + Δ * M.cmax ≤ M.cμ e)
    (hm1 : m1 ≤ ⌈100 * M.D / Δ ^ 2⌉₊) (hcap : ⌈100 * M.D / Δ ^ 2⌉₊ ≤ mdag) :
    M.tau inc ≤ firstAtLeast M.m M.R (⌈100 * M.D / Δ ^ 2⌉₊ : ℝ) ∧
      (M.m (M.tau inc) : ℝ) ≤ β * ⌈100 * M.D / Δ ^ 2⌉₊ + 1 ∧
      M.Jalg inc - M.H * M.cμ estar ≤ M.cmax * (2 * β * ⌈100 * M.D / Δ ^ 2⌉₊ + 1) := by
  have hD := hv.D_nonneg
  have hceil : 100 * M.D / Δ ^ 2 ≤ (⌈100 * M.D / Δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  generalize ⌈100 * M.D / Δ ^ 2⌉₊ = mΔ at hm1 hcap hceil ⊢
  have hm1pos := hlad.one_le_m1
  have hβ := hlad.one_lt_β
  have hmΔ1 : 1 ≤ mΔ := le_trans hm1pos hm1
  have hmΔpos : (0 : ℝ) < mΔ := by exact_mod_cast hmΔ1
  have hmΔd : (mΔ : ℝ) ≤ mdag := by exact_mod_cast hcap
  have hm1Δ : (m1 : ℝ) ≤ mΔ := by exact_mod_cast hm1
  -- the bound `4 u < Δ`
  have hu0 : 0 ≤ uH M.D mΔ := uH_nonneg hD hmΔpos.le
  have hu : 4 * uH M.D mΔ < Δ := by
    have h1 : M.D / mΔ ≤ Δ ^ 2 / 100 := by
      rw [div_le_div_iff₀ hmΔpos (by norm_num)]
      rw [div_le_iff₀ (by positivity)] at hceil
      linarith
    have hsq : Real.sqrt (M.D / mΔ) ≤ Δ / 10 := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    have h3 : 3 * M.D / mΔ ≤ 3 * Δ / 100 := by
      have h4 : Δ ^ 2 / 100 ≤ Δ / 100 := by
        linarith [mul_nonneg hΔ0.le (sub_nonneg.mpr hΔ1)]
      have h5 : 3 * M.D / mΔ = 3 * (M.D / mΔ) := by ring
      rw [h5]
      linarith
    unfold uH
    linarith
  obtain ⟨hR1, -, -, -, hmR, -⟩ := hlad.basic
  obtain ⟨hi1, hiR, hmi, hbelow⟩ := hlad.firstAtLeast_spec (x := (mΔ : ℝ)) hmΔpos hmΔd
  generalize hiΔ : firstAtLeast M.m M.R (mΔ : ℝ) = iΔ at hi1 hiR hmi hbelow ⊢
  have hmi' : mΔ ≤ M.m iΔ := by exact_mod_cast hmi
  have hA4 := fun e => lemmaA4 hv hG hmΔ1 hi1 hiR hmi' e
  -- `e⋆` is certified at `i_Δ`
  have hcert_star : M.certified iΔ estar := by
    have := (hA4 estar).2.1
    unfold certified
    linarith
  -- an ensemble in a lookahead set from `i_Δ` is not agreement-separated
  have hnotsep : ∀ j, iΔ < j → j ≤ M.R → ∀ e, M.inL iΔ j e → ¬ (M.aμ e ≤ M.α - Δ) := by
    intro j hij hjR e heL hsepA
    rcases heL with ht | ⟨hne, hsup⟩
    · rw [ht, hv.aμ_triv] at hsepA
      linarith [hv.α_lt_one]
    · have hq := (hA4 e).2.2.2.2.2 j hij hjR
      have hle : sSup (M.aLowQ j '' Set.Icc (M.Ilo iΔ j e) (M.Ihi iΔ j e))
          ≤ max (M.α - Δ + 3 * uH M.D mΔ) 0 := by
        apply csSup_le ((Set.nonempty_Icc.mpr hne).image _)
        rintro y ⟨q, hqm, rfl⟩
        unfold aLowQ
        apply max_le_max _ le_rfl
        have := radH_nonneg (σsq := q * (1 - q)) (m := M.m j) hD zero_le_one
        have := hq q hqm
        linarith
      have : max (M.α - Δ + 3 * uH M.D mΔ) 0 < M.α := max_lt (by linarith) hv.α_pos
      linarith
  -- if `c_max > 0`, the incumbent at `i_Δ` is `e⋆`
  have hinc_star : 0 < M.cmax → inc iΔ = estar := by
    intro hc
    by_contra hne
    obtain ⟨hcI, hminI⟩ := hinc iΔ hi1 hiR
    have h1 := hminI estar hcert_star
    rcases hsep (inc iΔ) hne with hA | hC
    · have := propD_agree hv hG.goodAgree hi1 hiR (inc iΔ)
      unfold certified at hcI
      linarith
    · have h2 := (propD_cost hv hG hi1 hiR (inc iΔ)).2.1
      have h3 := (hA4 estar).2.2.1
      have : 2 * M.cmax * uH M.D mΔ < Δ * M.cmax := by
        linarith [mul_pos hc (show 0 < Δ - 2 * uH M.D mΔ by linarith)]
      linarith
  -- the lookahead test holds at `i_Δ`
  have hstop : M.stopRule inc iΔ := by
    intro j hj
    obtain ⟨hlt, hjR⟩ := hv.J_sub iΔ j hj
    classical
    unfold Cont
    apply Finset.le_inf
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨-, heL, hne⟩ := he
    rw [WithTop.coe_le_coe]
    unfold stopVal contVal
    have key : M.cUp iΔ (inc iΔ) ≤ M.cLow iΔ e := by
      rcases eq_or_lt_of_le hv.cmax_nonneg with hc0 | hc
      · unfold cUp cLow
        rw [← hc0]
        exact (min_le_right _ _).trans (le_max_right _ _)
      · have hstar := hinc_star hc
        rw [hstar] at hne ⊢
        rcases hsep e hne with hA | hC
        · exact absurd hA (hnotsep j hlt hjR e heL)
        · have h1 := (hA4 e).2.2.2.1
          have h2 := (hA4 estar).2.2.1
          have : 4 * M.cmax * uH M.D mΔ ≤ Δ * M.cmax := by
            linarith [mul_nonneg hc.le (show 0 ≤ Δ - 4 * uH M.D mΔ by linarith)]
          linarith
    have hA : 0 ≤ M.γ ^ M.m iΔ * M.H := mul_nonneg (gpow_nonneg hv _) (H_pos hv).le
    have hB : 0 ≤ M.G (M.m iΔ) (M.m j) * M.oLow iΔ e :=
      mul_nonneg (G_nonneg hv _ _) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left key hA
    linarith
  -- the algorithm stops at or before `i_Δ`
  have hτ : M.tau inc ≤ iΔ := by
    by_contra h
    push Not at h
    obtain ⟨-, -, -, hmin⟩ := tau_spec hv inc
    exact (hmin iΔ hi1 h).2 hstop
  have hmτi : M.m (M.tau inc) ≤ M.m iΔ := m_mono hv hτ hiR
  have hmτ_le : (M.m (M.tau inc) : ℝ) ≤ β * mΔ + 1 := by
    have h2 := hlad.firstAtLeast_le (x := (mΔ : ℝ)) hm1Δ hmΔd
    rw [hiΔ] at h2
    calc (M.m (M.tau inc) : ℝ) ≤ M.m iΔ := by exact_mod_cast hmτi
      _ ≤ _ := h2
  refine ⟨hτ, hmτ_le, ?_⟩
  obtain ⟨hτ1, hτR, -, -⟩ := tau_spec hv inc
  have hmΔ0 : (0 : ℝ) ≤ mΔ := hmΔpos.le
  rcases eq_or_lt_of_le hv.cmax_nonneg with hc0 | hcpos
  · -- `c_max = 0`: all costs vanish
    have hJ := Jgam_sub_le hv (M.m (M.tau inc)) (M.ehat inc) estar 0 (by
      have h2 : M.cμ (M.ehat inc) ≤ 0 := hc0 ▸ (hv.cμ_mem _).2
      have h3 : 0 ≤ M.cμ estar := (hv.cμ_mem _).1
      have hA : 0 ≤ M.γ ^ M.m (M.tau inc) * M.H := mul_nonneg (gpow_nonneg hv _) (H_pos hv).le
      linarith [mul_le_mul_of_nonneg_left (h2.trans h3) hA])
    unfold Jalg
    rw [← hc0] at hJ ⊢
    linarith
  · have hexp := (one_sub_pow_mul_H_le hv.γ_pos hv.γ_lt_one (M.m (M.tau inc))).trans
      (min_le_left _ _)
    by_cases hed : M.ehat inc = estar
    · have hJ := Jgam_sub_le hv (M.m (M.tau inc)) (M.ehat inc) estar 0 (by rw [hed]; linarith)
      unfold Jalg
      have h1 : M.cmax * (1 - M.γ ^ M.m (M.tau inc)) * M.H ≤ M.cmax * (M.m (M.tau inc)) := by
        have := mul_le_mul_of_nonneg_left hexp hv.cmax_nonneg
        unfold H
        linarith
      have h2 : M.cmax * (M.m (M.tau inc) : ℝ) ≤ M.cmax * (2 * β * mΔ + 1) := by
        apply mul_le_mul_of_nonneg_left _ hv.cmax_nonneg
        linarith [mul_nonneg (show (0 : ℝ) ≤ β by linarith) hmΔ0]
      linarith
    · -- the algorithm stops before `i_Δ`
      have hτlt : M.tau inc < iΔ := by
        refine lt_of_le_of_ne hτ (fun h => hed ?_)
        unfold ehat
        rw [h]
        exact hinc_star hcpos
      obtain ⟨s, hs, hx1, hx2⟩ := exists_level hm1pos hm1Δ hmΔd
      have hxpos : (0 : ℝ) < mdag / 2 ^ s := lt_of_lt_of_le hmΔpos hx1
      have hxle : (mdag : ℝ) / 2 ^ s ≤ mdag :=
        div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
      obtain ⟨hj1, hjR, hmj, -⟩ := hlad.firstAtLeast_spec hxpos hxle
      have hmj_le := hlad.firstAtLeast_le (x := (mdag : ℝ) / 2 ^ s) (hm1Δ.trans hx1) hxle
      have hjJ := fun (hτj : M.tau inc < firstAtLeast M.m M.R ((mdag : ℝ) / 2 ^ s)) =>
        hlad.level_mem_J hs hτj
      generalize firstAtLeast M.m M.R ((mdag : ℝ) / 2 ^ s) = jΔ at hj1 hjR hmj hmj_le hjJ
      have hij : iΔ ≤ jΔ := by
        by_contra h
        push Not at h
        have := hbelow jΔ h
        linarith
      have hτj : M.tau inc < jΔ := lt_of_lt_of_le hτlt hij
      have hmj' : mΔ ≤ M.m jΔ := by exact_mod_cast (hx1.trans hmj)
      have hcert_j : M.certified jΔ estar := by
        have := (lemmaA4 hv hG hmΔ1 hj1 hjR hmj' estar).2.1
        unfold certified
        linarith
      have hL := propL hv hG hτ1 hτj hjR hcert_j
      obtain ⟨l1, l2, l3⟩ := lemma3 hv hG inc hinc (hjJ hτj) hL (Ne.symm hed)
      have hle : M.γ ^ M.m (M.tau inc) * M.H * M.cμ (M.ehat inc)
          ≤ M.Ccont (M.tau inc) jΔ estar := l1.trans (WithTop.coe_le_coe.mp (l2.trans l3))
      unfold Ccont at hle
      have hJ := Jgam_sub_le hv _ _ _ _ hle
      unfold Jalg
      have hmτj : M.m (M.tau inc) ≤ M.m jΔ := m_mono hv hτj.le hjR
      have hid := G_identity (M := M) hmτj
      have hG0 := G_nonneg hv (M.m (M.tau inc)) (M.m jΔ)
      have ho : M.G (M.m (M.tau inc)) (M.m jΔ) * M.oμ estar
          ≤ M.G (M.m (M.tau inc)) (M.m jΔ) * M.cmax :=
        mul_le_mul_of_nonneg_left (hv.oμ_mem estar).2 hG0
      have hexpj := (one_sub_pow_mul_H_le hv.γ_pos hv.γ_lt_one (M.m jΔ)).trans (min_le_left _ _)
      have h1 : (1 - M.γ ^ M.m jΔ) * M.H ≤ 2 * β * mΔ + 1 := by
        have : (1 - M.γ ^ M.m jΔ) * M.H ≤ M.m jΔ := by unfold H; exact hexpj
        linarith [mul_le_mul_of_nonneg_left hx2.le (show (0 : ℝ) ≤ β by linarith)]
      have h2 : M.cmax * ((1 - M.γ ^ M.m jΔ) * M.H) ≤ M.cmax * (2 * β * mΔ + 1) :=
        mul_le_mul_of_nonneg_left h1 hv.cmax_nonneg
      have h3 : M.cmax * ((1 - M.γ ^ M.m (M.tau inc)) * M.H + M.G (M.m (M.tau inc)) (M.m jΔ))
          = M.cmax * ((1 - M.γ ^ M.m jΔ) * M.H) := by rw [hid]
      linarith

end DiscModel

end CertifiedEnsembles
