import CertifiedEnsembles.Basic

/-!
# Geometric checkpoints with an exploration cap (Section 4.3 and Appendix A.3)

The checkpoints `m₀ = 0`, `m₁`, `m_{i+1} = min{⌈β m_i⌉, m†}`, the last checkpoint
`R = min{i : m_i = m†}`, and the tested checkpoints (7): the first checkpoints at or beyond the
levels `2^{-s} m†`, `s = 0, …, ⌊log₂(m†/m₁)⌋`, among the later checkpoints.
-/

open Real Finset

namespace CertifiedEnsembles

/-- The checkpoints `m₀ = 0`, `m₁ = m1` and `m_{i+1} = min{⌈β m_i⌉, m†}` for `i ≥ 1`. -/
noncomputable def ladderSeq (β : ℝ) (m1 mdag : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => m1
  | i + 2 => min ⌈β * (ladderSeq β m1 mdag (i + 1) : ℝ)⌉₊ mdag

open Classical in
/-- The index `R = min{i ≥ 1 : m_i = m†}` of the last checkpoint. -/
noncomputable def ladderR (β : ℝ) (m1 mdag : ℕ) : ℕ :=
  if h : ∃ i, 1 ≤ i ∧ ladderSeq β m1 mdag i = mdag then Nat.find h else 0

open Classical in
/-- The first checkpoint `min{j ≤ R : m_j ≥ x}` at or beyond the level `x` (`R` if there is none). -/
noncomputable def firstAtLeast (m : ℕ → ℕ) (R : ℕ) (x : ℝ) : ℕ :=
  if h : ∃ j, j ≤ R ∧ x ≤ m j then Nat.find h else R

/-- The tested checkpoints `𝓙_i` of (7); `Nat.log 2 (m† / m₁)` with natural division equals
`⌊log₂(m†/m₁)⌋`. -/
noncomputable def ladderJ (m : ℕ → ℕ) (R mdag m1 : ℕ) (i : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.log 2 (mdag / m1) + 1)).image
      (fun s => firstAtLeast m R ((mdag : ℝ) / 2 ^ s))).filter (fun j => i < j ∧ j ≤ R)

/-- The checkpoints `m`, the last index `R` and the tested checkpoints `J` are those of Section 4.3
with growth factor `β > 1`, first checkpoint `1 ≤ m₁ ≤ m†` and cap `m†`. -/
structure IsLadder (R : ℕ) (m : ℕ → ℕ) (J : ℕ → Finset ℕ) (β : ℝ) (m1 mdag : ℕ) : Prop where
  one_lt_β : 1 < β
  one_le_m1 : 1 ≤ m1
  m1_le : m1 ≤ mdag
  m_eq : ∀ i, m i = ladderSeq β m1 mdag i
  R_eq : R = ladderR β m1 mdag
  J_eq : ∀ i, J i = ladderJ m R mdag m1 i

/-- The exploration cap `m† = ⌈λ (T² D)^{1/3}⌉` of (6); `T` may be real (the effective horizon `H`
of the discounted stream). -/
noncomputable def capOf (lam T D : ℝ) : ℕ := ⌈lam * (T ^ 2 * D) ^ ((1 : ℝ) / 3)⌉₊

/-! ### Auxiliary facts about the checkpoints -/

namespace LadderAux

/-- Every checkpoint lies at or below the cap. -/
theorem seq_le {β : ℝ} {m1 mdag : ℕ} (hm1d : m1 ≤ mdag) : ∀ i, ladderSeq β m1 mdag i ≤ mdag
  | 0 => Nat.zero_le _
  | 1 => hm1d
  | _ + 2 => min_le_right _ _

/-- For `x ≥ 1` and `β > 1`, `⌈β x⌉ ≥ x + 1`. -/
theorem succ_le_ceil {β : ℝ} (hβ : 1 < β) {x : ℕ} (hx : 1 ≤ x) : x + 1 ≤ ⌈β * (x : ℝ)⌉₊ := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have h : (x : ℝ) < ⌈β * (x : ℝ)⌉₊ :=
    lt_of_lt_of_le (lt_mul_of_one_lt_left hx0 hβ) (Nat.le_ceil _)
  exact_mod_cast h

/-- The checkpoints grow by at least one per step until they reach the cap:
`m_{k+1} ≥ min{m₁ + k, m†}`. -/
theorem seq_lower {β : ℝ} {m1 mdag : ℕ} (hβ : 1 < β) (hm1 : 1 ≤ m1) (hm1d : m1 ≤ mdag) :
    ∀ k, min (m1 + k) mdag ≤ ladderSeq β m1 mdag (k + 1)
  | 0 => by
    show min (m1 + 0) mdag ≤ m1
    omega
  | k + 1 => by
    have ih := seq_lower hβ hm1 hm1d k
    have ha1 : 1 ≤ ladderSeq β m1 mdag (k + 1) := le_trans (by omega) ih
    have hc := succ_le_ceil hβ ha1
    show min (m1 + (k + 1)) mdag ≤ min ⌈β * (ladderSeq β m1 mdag (k + 1) : ℝ)⌉₊ mdag
    omega

/-- The checkpoints `m_i`, `i ≥ 1`, are at least one. -/
theorem one_le_seq {β : ℝ} {m1 mdag : ℕ} (hβ : 1 < β) (hm1 : 1 ≤ m1) (hm1d : m1 ≤ mdag)
    {i : ℕ} (hi : 1 ≤ i) : 1 ≤ ladderSeq β m1 mdag i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact le_trans (by omega) (seq_lower hβ hm1 hm1d k)

/-- Below the cap, the checkpoints increase strictly. -/
theorem lt_seq_succ {β : ℝ} {m1 mdag : ℕ} (hβ : 1 < β) (hm1 : 1 ≤ m1) (hm1d : m1 ≤ mdag)
    {i : ℕ} (hi : 1 ≤ i) (hlt : ladderSeq β m1 mdag i < mdag) :
    ladderSeq β m1 mdag i < ladderSeq β m1 mdag (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hc := succ_le_ceil hβ (one_le_seq hβ hm1 hm1d hi)
  show ladderSeq β m1 mdag (k + 1) < min ⌈β * (ladderSeq β m1 mdag (k + 1) : ℝ)⌉₊ mdag
  omega

/-- The checkpoints reach the cap. -/
theorem exists_eq {β : ℝ} {m1 mdag : ℕ} (hβ : 1 < β) (hm1 : 1 ≤ m1) (hm1d : m1 ≤ mdag) :
    ∃ i, 1 ≤ i ∧ ladderSeq β m1 mdag i = mdag := by
  refine ⟨mdag - 1 + 1, by omega, le_antisymm (seq_le hm1d _) ?_⟩
  exact le_trans (by omega) (seq_lower hβ hm1 hm1d (mdag - 1))

/-- `R ≥ 1`, `m_R = m†` and `m_k ≠ m†` for `1 ≤ k < R`. -/
theorem ladderR_spec {β : ℝ} {m1 mdag : ℕ} (hβ : 1 < β) (hm1 : 1 ≤ m1) (hm1d : m1 ≤ mdag) :
    1 ≤ ladderR β m1 mdag ∧ ladderSeq β m1 mdag (ladderR β m1 mdag) = mdag ∧
      ∀ k, 1 ≤ k → k < ladderR β m1 mdag → ladderSeq β m1 mdag k ≠ mdag := by
  have hex := exists_eq hβ hm1 hm1d
  rw [ladderR, dif_pos hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hkR heq => Nat.find_min hex hkR ⟨hk, heq⟩⟩

/-- The first checkpoint at or beyond a level never exceeds `R`. -/
theorem firstAtLeast_le_R (m : ℕ → ℕ) (R : ℕ) (x : ℝ) : firstAtLeast m R x ≤ R := by
  unfold firstAtLeast
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- The characterization of the first checkpoint at or beyond a level that is attained. -/
theorem firstAtLeast_of_exists {m : ℕ → ℕ} {R : ℕ} {x : ℝ} (hex : ∃ j, j ≤ R ∧ x ≤ m j) :
    x ≤ m (firstAtLeast m R x) ∧ ∀ j < firstAtLeast m R x, ¬ (j ≤ R ∧ x ≤ m j) := by
  rw [firstAtLeast, dif_pos hex]
  exact ⟨(Nat.find_spec hex).2, fun j hj => Nat.find_min hex hj⟩

/-- The first checkpoints at the levels `2^{-s} m†`, `s ≤ ⌊log₂(m†/m₁)⌋`, are tested at every
earlier checkpoint. -/
theorem mem_ladderJ {m : ℕ → ℕ} {R mdag m1 s i : ℕ} (hs : s ≤ Nat.log 2 (mdag / m1))
    (hi : i < firstAtLeast m R ((mdag : ℝ) / 2 ^ s)) :
    firstAtLeast m R ((mdag : ℝ) / 2 ^ s) ∈ ladderJ m R mdag m1 i := by
  rw [ladderJ, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨s, Finset.mem_range.2 (Nat.lt_succ_of_le hs), rfl⟩, hi, firstAtLeast_le_R _ _ _⟩

end LadderAux

variable {R : ℕ} {m : ℕ → ℕ} {J : ℕ → Finset ℕ} {β : ℝ} {m1 mdag : ℕ}

/-- The checkpoints increase strictly up to the cap, end at the cap, and `R ≥ 1`. -/
theorem IsLadder.basic (h : IsLadder R m J β m1 mdag) :
    1 ≤ R ∧ m 0 = 0 ∧ m 1 = m1 ∧ (∀ i < R, m i < m (i + 1)) ∧ m R = mdag ∧
      (∀ i < R, m i < mdag) := by
  obtain ⟨hR1, hRm, hRmin⟩ := LadderAux.ladderR_spec h.one_lt_β h.one_le_m1 h.m1_le
  rw [← h.R_eq] at hR1 hRm hRmin
  have hm := h.m_eq
  have hlt : ∀ i < R, m i < mdag := by
    intro i hi
    rw [hm]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact lt_of_lt_of_le h.one_le_m1 h.m1_le
    · exact lt_of_le_of_ne (LadderAux.seq_le h.m1_le i) (hRmin i hi0 hi)
  refine ⟨hR1, by rw [hm]; rfl, by rw [hm]; rfl, ?_, by rw [hm]; exact hRm, hlt⟩
  intro i hi
  have hmi := hlt i hi
  rw [hm, hm]
  rw [hm] at hmi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact h.one_le_m1
  · exact LadderAux.lt_seq_succ h.one_lt_β h.one_le_m1 h.m1_le hi0 hmi

/-- The tested checkpoints are later checkpoints: `𝓙_i ⊆ {i+1, …, R}`. -/
theorem IsLadder.J_sub (h : IsLadder R m J β m1 mdag) (i j : ℕ) (hj : j ∈ J i) : i < j ∧ j ≤ R := by
  rw [h.J_eq, ladderJ, Finset.mem_filter] at hj
  exact hj.2

/-- The last checkpoint is tested at every earlier checkpoint (the level `s = 0`). -/
theorem IsLadder.R_mem_J (h : IsLadder R m J β m1 mdag) {i : ℕ} (hi : i < R) : R ∈ J i := by
  obtain ⟨-, -, -, -, hRm, hlt⟩ := h.basic
  have h0 : ((mdag : ℝ) / 2 ^ 0) = mdag := by simp
  have hex : ∃ j, j ≤ R ∧ ((mdag : ℝ) / 2 ^ 0) ≤ m j := ⟨R, le_rfl, by rw [h0, hRm]⟩
  have hfR : firstAtLeast m R ((mdag : ℝ) / 2 ^ 0) = R := by
    obtain ⟨hge, -⟩ := LadderAux.firstAtLeast_of_exists hex
    refine le_antisymm (LadderAux.firstAtLeast_le_R _ _ _) (not_lt.1 fun hcon => ?_)
    have hge' : mdag ≤ m (firstAtLeast m R ((mdag : ℝ) / 2 ^ 0)) :=
      Nat.cast_le.1 (le_trans (le_of_eq h0.symm) hge)
    exact absurd hge' (not_le.2 (hlt _ hcon))
  have hi' : i < firstAtLeast m R ((mdag : ℝ) / 2 ^ 0) := by rw [hfR]; exact hi
  have hmem := LadderAux.mem_ladderJ (m := m) (m1 := m1) (s := 0) (Nat.zero_le _) hi'
  rw [hfR] at hmem
  rw [h.J_eq]
  exact hmem

/-- Growth of the checkpoints: `m_j ≤ ⌈β m_{j-1}⌉ ≤ β m_{j-1} + 1` for `2 ≤ j ≤ R`. -/
theorem IsLadder.step_le (h : IsLadder R m J β m1 mdag) {j : ℕ} (hj2 : 2 ≤ j) (hjR : j ≤ R) :
    (m j : ℝ) ≤ β * m (j - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hk : k + 2 - 1 = k + 1 := by omega
  rw [hk, h.m_eq, h.m_eq]
  have hβ0 : 0 ≤ β * (ladderSeq β m1 mdag (k + 1) : ℝ) :=
    mul_nonneg (by linarith [h.one_lt_β]) (Nat.cast_nonneg _)
  calc ((ladderSeq β m1 mdag (k + 2) : ℕ) : ℝ)
      ≤ (⌈β * (ladderSeq β m1 mdag (k + 1) : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast (min_le_left _ _ : ladderSeq β m1 mdag (k + 2) ≤ _)
    _ ≤ β * (ladderSeq β m1 mdag (k + 1) : ℝ) + 1 := (Nat.ceil_lt_add_one hβ0).le

/-- The first checkpoint at or beyond a level `x ≤ m†` is a checkpoint `1 ≤ j ≤ R` with `m_j ≥ x`,
and all earlier checkpoints lie below `x`. -/
theorem IsLadder.firstAtLeast_spec (h : IsLadder R m J β m1 mdag) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ mdag) :
    1 ≤ firstAtLeast m R x ∧ firstAtLeast m R x ≤ R ∧ x ≤ m (firstAtLeast m R x) ∧
      ∀ j < firstAtLeast m R x, (m j : ℝ) < x := by
  obtain ⟨-, hm0, -, -, hRm, -⟩ := h.basic
  have hex : ∃ j, j ≤ R ∧ x ≤ m j := ⟨R, le_rfl, by rw [hRm]; exact hx⟩
  obtain ⟨hge, hmin⟩ := LadderAux.firstAtLeast_of_exists hex
  have hle := LadderAux.firstAtLeast_le_R m R x
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 => ?_, hle, hge, fun j hj => ?_⟩
  · rw [h0, hm0, Nat.cast_zero] at hge
    linarith
  · exact not_le.1 fun hxj => hmin j hj ⟨by omega, hxj⟩

/-- The first checkpoint at or beyond a level `x ∈ [m₁, m†]` lies at most at `β x + 1`. -/
theorem IsLadder.firstAtLeast_le (h : IsLadder R m J β m1 mdag) {x : ℝ} (hx1 : (m1 : ℝ) ≤ x)
    (hx : x ≤ mdag) : (m (firstAtLeast m R x) : ℝ) ≤ β * x + 1 := by
  have hm1pos : (1 : ℝ) ≤ m1 := by exact_mod_cast h.one_le_m1
  have hx0 : 0 < x := by linarith
  obtain ⟨h1, hR, -, hbelow⟩ := h.firstAtLeast_spec hx0 hx
  have hβ := h.one_lt_β
  rcases Nat.lt_or_ge (firstAtLeast m R x) 2 with hlt | hge
  · have h1' : firstAtLeast m R x = 1 := by omega
    rw [h1', (h.basic).2.2.1]
    nlinarith
  · have hstep := h.step_le hge hR
    have hprev := hbelow (firstAtLeast m R x - 1) (by omega)
    have : β * (m (firstAtLeast m R x - 1) : ℝ) ≤ β * x :=
      mul_le_mul_of_nonneg_left hprev.le (by linarith)
    linarith

/-- For `m₁ ≤ x ≤ m†` there is a level `x ≤ 2^{-s} m† < 2x` with `s ≤ ⌊log₂(m†/m₁)⌋`
(proof of Theorem 3). -/
theorem exists_level {m1 mdag : ℕ} (hm1 : 1 ≤ m1) {x : ℝ} (hx1 : (m1 : ℝ) ≤ x) (hx : x ≤ mdag) :
    ∃ s, s ≤ Nat.log 2 (mdag / m1) ∧ x ≤ (mdag : ℝ) / 2 ^ s ∧ (mdag : ℝ) / 2 ^ s < 2 * x := by
  set L := Nat.log 2 (mdag / m1) with hL
  -- The smallest level is below `2 m₁ ≤ 2x`.
  have hlast : (mdag : ℝ) / 2 ^ L < 2 * x := by
    have h1 : mdag / m1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : mdag < 2 ^ (L + 1) * m1 := (Nat.div_lt_iff_lt_mul (by omega)).1 h1
    have h3 : (mdag : ℝ) < 2 ^ (L + 1) * m1 := by exact_mod_cast h2
    have h4 : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_lt_iff₀ h4]
    calc (mdag : ℝ) < 2 ^ (L + 1) * m1 := h3
      _ = 2 * m1 * 2 ^ L := by ring
      _ ≤ 2 * x * 2 ^ L := by gcongr
  classical
  have hex : ∃ s, (mdag : ℝ) / 2 ^ s < 2 * x := ⟨L, hlast⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hlast, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using hx
  · have hprev := not_lt.1 (Nat.find_min hex (Nat.sub_lt hpos one_pos))
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← div_div]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- The first checkpoint at or beyond a level `2^{-s} m†` with `s ≤ ⌊log₂(m†/m₁)⌋` is tested at
every earlier checkpoint. -/
theorem IsLadder.level_mem_J (h : IsLadder R m J β m1 mdag) {s : ℕ}
    (hs : s ≤ Nat.log 2 (mdag / m1)) {i : ℕ} (hi : i < firstAtLeast m R ((mdag : ℝ) / 2 ^ s)) :
    firstAtLeast m R ((mdag : ℝ) / 2 ^ s) ∈ J i := by
  rw [h.J_eq]
  exact LadderAux.mem_ladderJ hs hi

/-- The number of checkpoints is at most `R̄ = 2 + ⌈log_β(T/m₁)⌉` if `m† < T` (Appendix A.3). -/
theorem IsLadder.R_le (h : IsLadder R m J β m1 mdag) {T : ℝ} (hT : (mdag : ℝ) < T) :
    (R : ℝ) ≤ 2 + ⌈Real.logb β (T / m1)⌉₊ := by
  obtain ⟨-, -, hm1eq, -, -, hlt⟩ := h.basic
  have hβ := h.one_lt_β
  have hβ0 : 0 < β := by linarith
  -- Before the cap, `m_{k+1} ≥ β^k m₁`.
  have hgeo : ∀ k, k + 1 < R → β ^ k * m1 ≤ (m (k + 1) : ℝ) := by
    intro k
    induction k with
    | zero => intro _; rw [hm1eq]; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hcap := hlt (k + 2) hk
      have heq : m (k + 2) = ⌈β * (m (k + 1) : ℝ)⌉₊ := by
        rw [h.m_eq (k + 2), h.m_eq (k + 1)]
        rw [h.m_eq (k + 2)] at hcap
        show min _ mdag = _
        have : ladderSeq β m1 mdag (k + 2)
            = min ⌈β * (ladderSeq β m1 mdag (k + 1) : ℝ)⌉₊ mdag := rfl
        rw [this] at hcap
        exact min_eq_left (by omega)
      rw [heq]
      calc β ^ (k + 1) * m1 = β * (β ^ k * m1) := by ring
        _ ≤ β * (m (k + 1) : ℝ) := mul_le_mul_of_nonneg_left hprev hβ0.le
        _ ≤ ⌈β * (m (k + 1) : ℝ)⌉₊ := Nat.le_ceil _
  have hm1pos : (0 : ℝ) < m1 := by exact_mod_cast h.one_le_m1
  rcases Nat.lt_or_ge R 2 with hR | hR
  · have : (R : ℝ) ≤ 2 := by exact_mod_cast hR.le
    have : (0 : ℝ) ≤ (⌈Real.logb β (T / m1)⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  · have hk := hgeo (R - 2) (by omega)
    have hR1 : R - 2 + 1 = R - 1 := by omega
    rw [hR1] at hk
    have hcapR := hlt (R - 1) (by omega)
    have hT0 : 0 < T := lt_of_le_of_lt (Nat.cast_nonneg _) hT
    have hpow : β ^ (R - 2) < T / m1 := by
      rw [lt_div_iff₀ hm1pos]
      calc β ^ (R - 2) * m1 ≤ (m (R - 1) : ℝ) := hk
        _ < mdag := by exact_mod_cast hcapR
        _ < T := hT
    have hlog : ((R - 2 : ℕ) : ℝ) < Real.logb β (T / m1) := by
      rw [Real.lt_logb_iff_rpow_lt hβ (div_pos hT0 hm1pos), Real.rpow_natCast]
      exact hpow
    have hceil : R - 2 < ⌈Real.logb β (T / m1)⌉₊ := Nat.lt_ceil.2 hlog
    have : R ≤ 2 + ⌈Real.logb β (T / m1)⌉₊ := by omega
    exact_mod_cast this

/-- `m† ≤ λ (T² D)^{1/3} + 1` (Lemma 2). -/
theorem capOf_le {lam T D : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T) (hD : 0 ≤ D) :
    (capOf lam T D : ℝ) ≤ lam * (T ^ 2 * D) ^ ((1 : ℝ) / 3) + 1 := by
  have h0 : 0 ≤ lam * (T ^ 2 * D) ^ ((1 : ℝ) / 3) :=
    mul_nonneg hlam (Real.rpow_nonneg (mul_nonneg (pow_nonneg hT 2) hD) _)
  exact (Nat.ceil_lt_add_one h0).le

/-- `m† < T` whenever `T > (λ D^{1/3} + 1)³` (Section 5.2 and Appendix A.3). -/
theorem capOf_lt {lam T D : ℝ} (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hT : (lam * D ^ ((1 : ℝ) / 3) + 1) ^ 3 < T) : (capOf lam T D : ℝ) < T := by
  set d := D ^ ((1 : ℝ) / 3) with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg hD _
  set c := lam * d + 1 with hc
  have hc1 : 1 ≤ c := by nlinarith [mul_nonneg hlam hd0]
  have hT0 : 0 < T := lt_of_lt_of_le (pow_pos (by linarith) 3) hT.le
  set x := T ^ ((1 : ℝ) / 3) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hT0.le _
  have hx3 : x ^ 3 = T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    norm_num
  have hxc : c < x := by
    refine not_le.1 fun hcon => ?_
    have : x ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hx0 hcon 3
    linarith
  have hcap : (capOf lam T D : ℝ) ≤ lam * (T ^ 2 * D) ^ ((1 : ℝ) / 3) + 1 :=
    capOf_le hlam hT0.le hD
  have hy : (T ^ 2 * D) ^ ((1 : ℝ) / 3) = x ^ 2 * d := by
    rw [Real.mul_rpow (sq_nonneg T) hD, hd]
    congr 1
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le,
      ← Real.rpow_mul hT0.le]
    norm_num
  rw [hy] at hcap
  have hx1 : 1 < x := lt_of_le_of_lt hc1 hxc
  have h1 : c * x ^ 2 < x * x ^ 2 := mul_lt_mul_of_pos_right hxc (by positivity)
  have h2 : 1 < x ^ 2 := one_lt_pow₀ hx1 (by norm_num)
  have h3 : x ^ 3 = x * x ^ 2 := by ring
  have h4 : c * x ^ 2 = lam * (x ^ 2 * d) + x ^ 2 := by rw [hc]; ring
  linarith

end CertifiedEnsembles
