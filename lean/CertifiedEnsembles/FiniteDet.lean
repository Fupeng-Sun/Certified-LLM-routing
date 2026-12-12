import CertifiedEnsembles.FiniteModel

/-!
# Deterministic consequences of the event `𝒢` on a finite stream

Proposition 2 (confidence bounds), the deterministic part of Theorem 1 (agreement) and
Lemmas 2 (exploration cap) and 3 (stopping), for any checkpoints fixed in advance and any choice of
the incumbent. The probability of `𝒢` is bounded in `FiniteProb.lean`.
-/

open Real Finset

namespace CertifiedEnsembles

/-! ## Auxiliary facts about checkpoints and averages -/

namespace FiniteDetAux

open FiniteModel

variable {E : Type*} {M : FiniteModel E}

theorem m_mono (hv : M.Valid) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.R) : M.m i ≤ M.m j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hv.m_lt k (by omega)).le

theorem m_strict (hv : M.Valid) {i j : ℕ} (hij : i < j) (hj : j ≤ M.R) : M.m i < M.m j :=
  (hv.m_lt i (by omega)).trans_le (FiniteDetAux.m_mono hv hij hj)

theorem m_lt_T (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : M.m i < M.T :=
  (FiniteDetAux.m_mono hv hi le_rfl).trans_lt hv.m_R_lt

theorem m_pos (hv : M.Valid) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) : 0 < M.m i := by
  have h := FiniteDetAux.m_strict hv (show 0 < i by omega) hiR
  rwa [hv.m_zero] at h

theorem T_pos (hv : M.Valid) : 0 < M.T := (Nat.zero_le _).trans_lt hv.m_R_lt

/-- `T - m_i > 0` as a real number. -/
theorem T_sub_m_pos (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : (0 : ℝ) < (M.T : ℝ) - M.m i := by
  have : ((M.m i : ℕ) : ℝ) < M.T := by exact_mod_cast FiniteDetAux.m_lt_T hv hi
  linarith

theorem scale_pos (hv : M.Valid) {i : ℕ} (hi : i ≤ M.R) : 0 < M.scale i := by
  unfold FiniteModel.scale
  have := FiniteDetAux.T_sub_m_pos hv hi
  have hT : (0 : ℝ) < M.T := by exact_mod_cast FiniteDetAux.T_pos hv
  positivity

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

theorem o_mem (hv : M.Valid) (e : E) {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ M.T) :
    0 ≤ avg (M.o e) lo hi ∧ avg (M.o e) lo hi ≤ M.cmax :=
  avg_mem_Icc hlt fun t ht => by
    have ht' := (Finset.mem_Ico.mp ht).2.trans_le hhi
    have h1 := hv.c_nonneg e t ht'
    have h2 := hv.c_le_call e t ht'
    have h3 := hv.call_le t ht'
    unfold FiniteModel.o
    constructor <;> linarith

/-- The first identity of (eq:identities), solved for the average over the remaining queries:
`g_{>i}(e) - ĝ_i(e) = T/(T - m_i) (g(e) - ĝ_i(e))`. -/
theorem rem_sub_hat (hv : M.Valid) (f : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) :
    avg f (M.m i) M.T - avg f 0 (M.m i) = M.scale i * (avg f 0 M.T - avg f 0 (M.m i)) := by
  have h0 := FiniteDetAux.m_pos hv hi hiR
  have h1 := FiniteDetAux.m_lt_T hv hiR
  have hs := avg_split (f := f) h0 h1
  simp only [Nat.cast_zero, sub_zero] at hs
  have hT : (0 : ℝ) < M.T := by exact_mod_cast FiniteDetAux.T_pos hv
  have hTm := FiniteDetAux.T_sub_m_pos hv hiR
  unfold FiniteModel.scale
  rw [hs]
  field_simp
  ring

end FiniteDetAux

namespace FiniteModel

variable {E : Type*} [Fintype E] [DecidableEq E] {M : FiniteModel E}


/-! ## Well-posedness -/

/-- `𝒢 ⊆ 𝒢ᵃ`. -/
theorem Good.goodAgree (hG : M.Good) : M.GoodAgree := by
  intro i hi hiR e
  have h := abs_le.mp (hG.1 i hi hiR e).1
  linarith [h.2]

/-- The trivial ensemble is certified at every checkpoint, so an incumbent exists (Section 4.3). -/
theorem certified_triv (hv : M.Valid) {i : ℕ} (hiR : i ≤ M.R) : M.certified i M.triv := by
  unfold certified aLow alphaRed
  rw [if_pos rfl]
  apply max_le _ zero_le_one
  have hTm := FiniteDetAux.T_sub_m_pos hv hiR
  rw [div_le_one hTm]
  have hT : (0 : ℝ) ≤ M.T := Nat.cast_nonneg _
  nlinarith [hv.α_lt_one]

/-- An incumbent exists. -/
theorem exists_isIncumbent (hv : M.Valid) : ∃ inc : ℕ → E, M.IsIncumbent inc := by
  classical
  have h : ∀ i, ∃ e, 1 ≤ i → i ≤ M.R →
      M.certified i e ∧ ∀ e', M.certified i e' → M.cUp i e ≤ M.cUp i e' := by
    intro i
    by_cases hi : i ≤ M.R
    · obtain ⟨e, he, hmin⟩ := (Finset.univ.filter (M.certified i)).exists_min_image (M.cUp i)
        ⟨M.triv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, certified_triv hv hi⟩⟩
      exact ⟨e, fun _ _ => ⟨(Finset.mem_filter.mp he).2,
        fun e' he' => hmin e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩)⟩⟩
    · exact ⟨M.triv, fun _ h => absurd h hi⟩
  choose inc hinc using h
  exact ⟨inc, fun i h1 h2 => hinc i h1 h2⟩

/-- The algorithm stops at a checkpoint `1 ≤ τ ≤ R` at which `𝓙_τ = ∅` or the lookahead test
holds, and it does not stop earlier. -/
theorem tau_spec (hv : M.Valid) (inc : ℕ → E) :
    1 ≤ M.tau inc ∧ M.tau inc ≤ M.R ∧ (M.J (M.tau inc) = ∅ ∨ M.stopRule inc (M.tau inc)) ∧
      ∀ i, 1 ≤ i → i < M.tau inc → M.J i ≠ ∅ ∧ ¬ M.stopRule inc i := by
  classical
  have hJR : M.J M.R = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have := hv.J_sub _ _ hj
    omega
  have hex : ∃ i, 1 ≤ i ∧ i ≤ M.R ∧ (M.J i = ∅ ∨ M.stopRule inc i) :=
    ⟨M.R, hv.one_le_R, le_rfl, Or.inl hJR⟩
  unfold tau
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨h1, h2, h3, fun i hi1 hi2 => ?_⟩
  have hmin := Nat.find_min hex hi2
  have hiR : i ≤ M.R := by omega
  constructor
  · intro hJ
    exact hmin ⟨hi1, hiR, Or.inl hJ⟩
  · intro hs
    exact hmin ⟨hi1, hiR, Or.inr hs⟩

/-- The reduced target satisfies `m_i + (T - m_i) α_i ≥ α T` (3) and `α_i ≤ α`. -/
theorem alphaRed_spec (hv : M.Valid) {i : ℕ} (hiR : i ≤ M.R) :
    M.α * M.T ≤ M.m i + ((M.T : ℝ) - M.m i) * M.alphaRed i ∧ M.alphaRed i ≤ M.α := by
  have hTm := FiniteDetAux.T_sub_m_pos hv hiR
  have hm0 : (0 : ℝ) ≤ M.m i := Nat.cast_nonneg _
  have hα0 := hv.α_pos
  have hα1 := hv.α_lt_one
  unfold alphaRed
  constructor
  · rcases le_total ((M.α * M.T - M.m i) / ((M.T : ℝ) - M.m i)) 0 with h | h
    · rw [max_eq_right h]
      have := (div_le_iff₀ hTm).mp h
      linarith
    · rw [max_eq_left h]
      have : ((M.T : ℝ) - M.m i) * ((M.α * M.T - M.m i) / ((M.T : ℝ) - M.m i))
          = M.α * M.T - M.m i := by
        field_simp
      linarith
  · apply max_le _ hα0.le
    rw [div_le_iff₀ hTm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα1.le) hm0]

/-- The continuation value is at most the value of every qualifying switch. -/
theorem Cont_le_contVal (inc : ℕ → E) {i j : ℕ} {e : E} (he : M.inL i j e) (hne : e ≠ inc i) :
    M.Cont inc i j ≤ ((M.contVal i j e : ℝ) : WithTop ℝ) := by
  classical
  unfold Cont
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hne⟩)

/-! ## Proposition 2 -/

/-- Proposition 2(i), agreement part; it holds on the larger event `𝒢ᵃ`. -/
theorem prop2_i_agree (hv : M.Valid) (hG : M.GoodAgree) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R)
    (e : E) : M.aLow i e ≤ M.aRem i e := by
  have hmT := FiniteDetAux.m_lt_T hv hiR
  unfold aLow
  split_ifs with he
  · rw [he]
    exact (FiniteDetAux.a_triv_avg hv hmT le_rfl).ge
  · apply max_le _ (FiniteDetAux.a_mem hv e hmT le_rfl).1
    have key := FiniteDetAux.rem_sub_hat hv (M.a e) hi hiR
    change M.aRem i e - M.aHat i e = M.scale i * (M.aBar e - M.aHat i e) at key
    have hs := FiniteDetAux.scale_pos hv hiR
    have hGi := hG i hi hiR e
    have h1 : M.scale i * (M.aHat i e - M.aBar e) ≤ M.scale i * M.radA i e :=
      mul_le_mul_of_nonneg_left (by linarith) hs.le
    show M.aHat i e - M.scale i * M.radA i e ≤ M.aRem i e
    linarith

/-- Proposition 2(i), cost part, including the lower bound `c̲_i(e) ≤ c_{>i}(e)` used in (iii). -/
theorem prop2_i_cost (hv : M.Valid) (hG : M.Good) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ M.R) (e : E) :
    M.cLow i e ≤ M.cRem i e ∧ M.cRem i e ≤ M.cUp i e := by
  have hmT := FiniteDetAux.m_lt_T hv hiR
  have key := FiniteDetAux.rem_sub_hat hv (M.c e) hi hiR
  change M.cRem i e - M.cHat i e = M.scale i * (M.cBar e - M.cHat i e) at key
  have hs := FiniteDetAux.scale_pos hv hiR
  have hGi := abs_le.mp (hG.1 i hi hiR e).2.1
  have hc := FiniteDetAux.c_mem hv e hmT le_rfl
  change 0 ≤ M.cRem i e ∧ M.cRem i e ≤ M.cmax at hc
  have h1 : M.scale i * (M.cHat i e - M.cBar e) ≤ M.scale i * M.radC i e :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  have h2 : M.scale i * (M.cBar e - M.cHat i e) ≤ M.scale i * M.radC i e :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  unfold cLow cUp
  exact ⟨max_le (by linarith) hc.1, le_min (by linarith) hc.2⟩

/-- Proposition 2(ii): every ensemble certified at checkpoint `j` lies in `𝓛_{i,j}`. -/
theorem prop2_ii (hv : M.Valid) (hG : M.Good) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjR : j ≤ M.R)
    {e : E} (he : M.certified j e) : M.inL i j e := by
  by_cases het : e = M.triv
  · exact Or.inl het
  right
  have hiR : i ≤ M.R := by omega
  have hmi := FiniteDetAux.m_pos hv hi hiR
  have hmij := FiniteDetAux.m_strict hv hij hjR
  have hmjT := FiniteDetAux.m_lt_T hv hjR
  have hmi' : (0 : ℝ) < M.m i := by exact_mod_cast hmi
  have hmij' : (M.m i : ℝ) < M.m j := by exact_mod_cast hmij
  have hmj' : (0 : ℝ) < M.m j := hmi'.trans hmij'
  -- the second identity of (eq:identities)
  have hs2 := avg_split (f := M.a e) hmi hmij
  simp only [Nat.cast_zero, sub_zero] at hs2
  change M.aHat j e = (M.m i : ℝ) / M.m j * M.aHat i e
    + ((M.m j : ℝ) - M.m i) / M.m j * M.aBlock i j e at hs2
  have hblk := FiniteDetAux.a_mem hv e hmij hmjT.le
  change 0 ≤ M.aBlock i j e ∧ M.aBlock i j e ≤ 1 at hblk
  have hhatj := FiniteDetAux.a_mem hv e (hmi.trans hmij) hmjT.le
  change 0 ≤ M.aHat j e ∧ M.aHat j e ≤ 1 at hhatj
  -- the plausible change
  have key := FiniteDetAux.rem_sub_hat hv (M.a e) hi hiR
  change M.aRem i e - M.aHat i e = M.scale i * (M.aBar e - M.aHat i e) at key
  have hs := FiniteDetAux.scale_pos hv hiR
  have hGi := abs_le.mp (hG.1 i hi hiR e).1
  have hGb := abs_le.mp (hG.2 i j hi hij hjR e).1
  have h1 : M.scale i * (M.aHat i e - M.aBar e) ≤ M.scale i * M.radA i e :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  have h2 : M.scale i * (M.aBar e - M.aHat i e) ≤ M.scale i * M.radA i e :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  set rb := rad M.D (1 / 4) 1 (M.m j - M.m i) (M.T - M.m i) with hrb
  set w : ℝ := ((M.m j : ℝ) - M.m i) / M.m j with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hmj'.le
  have hv' : (M.m i : ℝ) / M.m j = 1 - w := by rw [hw]; field_simp; ring
  have hb1 : M.aBlock i j e - M.aHat i e ≤ M.scale i * M.radA i e + rb := by linarith
  have hb2 : M.aHat i e - M.aBlock i j e ≤ M.scale i * M.radA i e + rb := by linarith
  have hrA : M.rA i j e = w * (M.scale i * M.radA i e + rb) := rfl
  have hd1 := mul_le_mul_of_nonneg_left hb1 hw0
  have hd2 := mul_le_mul_of_nonneg_left hb2 hw0
  have hwb0 : 0 ≤ w * M.aBlock i j e := mul_nonneg hw0 hblk.1
  have hwb1 : w * M.aBlock i j e ≤ w := by nlinarith
  have hq : M.Ilo i j e ≤ M.aHat j e ∧ M.aHat j e ≤ M.Ihi i j e := by
    unfold Ilo Ihi
    rw [if_neg het, if_neg het]
    have e1 : (M.m i : ℝ) * M.aHat i e / M.m j = (1 - w) * M.aHat i e := by
      rw [← hv']; ring
    have e2 : ((M.m i : ℝ) * M.aHat i e + ((M.m j : ℝ) - M.m i)) / M.m j
        = (1 - w) * M.aHat i e + w := by
      rw [← hv', hw]; ring
    rw [e1, e2, hrA]
    rw [hv'] at hs2
    refine ⟨max_le ?_ (max_le ?_ hhatj.1), le_min ?_ (le_min ?_ hhatj.2)⟩
    · linarith
    · linarith
    · linarith
    · linarith
  refine ⟨hq.1.trans hq.2, ?_⟩
  have hbdd : BddAbove (M.aLowQ j '' Set.Icc (M.Ilo i j e) (M.Ihi i j e)) := by
    refine ⟨max (M.Ihi i j e) 0, ?_⟩
    rintro _ ⟨q, hq', rfl⟩
    unfold aLowQ
    have : 0 ≤ M.scale j * rad M.D (q * (1 - q)) 1 (M.m j) M.T :=
      mul_nonneg (FiniteDetAux.scale_pos hv hjR).le (rad_nonneg hv.D_nonneg zero_le_one)
    exact max_le_max (by linarith [hq'.2]) le_rfl
  have heq : M.aLow j e = M.aLowQ j (M.aHat j e) := by
    unfold aLow
    rw [if_neg het]
    rfl
  calc M.alphaRed j ≤ M.aLow j e := he
    _ = M.aLowQ j (M.aHat j e) := heq
    _ ≤ sSup (M.aLowQ j '' Set.Icc (M.Ilo i j e) (M.Ihi i j e)) :=
      le_csSup hbdd ⟨M.aHat j e, hq, rfl⟩

/-- Proposition 2(iii): `Cont_{i→j} ≤ C_{i→j}(e)` for every `e ∈ 𝓛_{i,j}` other than `ê_i`. -/
theorem prop2_iii (hv : M.Valid) (hG : M.Good) (inc : ℕ → E) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjR : j ≤ M.R) {e : E} (he : M.inL i j e) (hne : e ≠ inc i) :
    M.Cont inc i j ≤ ((M.Ccont i j e : ℝ) : WithTop ℝ) := by
  refine (Cont_le_contVal inc he hne).trans (WithTop.coe_le_coe.mpr ?_)
  have hiR : i ≤ M.R := by omega
  have hmij := FiniteDetAux.m_strict hv hij hjR
  have hmjT := FiniteDetAux.m_lt_T hv hjR
  have hmiT := FiniteDetAux.m_lt_T hv hiR
  -- `C_{i→j}(e) = (T - m_i) c_{>i}(e) + (m_j - m_i) o_{i:j}(e)`
  have hsplit : M.Ccont i j e
      = ((M.T : ℝ) - M.m i) * M.cRem i e + ((M.m j : ℝ) - M.m i) * M.oBlock i j e := by
    unfold Ccont cRem oBlock
    rw [← FiniteDetAux.sum_eq_mul_avg _ hmiT.le, ← FiniteDetAux.sum_eq_mul_avg _ hmij.le,
      ← Finset.sum_Ico_consecutive _ hmij.le hmjT.le]
    simp only [FiniteModel.o, Finset.sum_sub_distrib]
    ring
  have hc := (prop2_i_cost hv hG hi hiR e).1
  -- the lower bound on the overhead over the block
  have ho : M.oLowBlock i j e ≤ M.oBlock i j e := by
    have hoBlk := FiniteDetAux.o_mem hv e hmij hmjT.le
    change 0 ≤ M.oBlock i j e ∧ _ at hoBlk
    have key := FiniteDetAux.rem_sub_hat hv (M.o e) hi hiR
    change M.oRem i e - M.oHat i e = M.scale i * (M.oBar e - M.oHat i e) at key
    have hs := FiniteDetAux.scale_pos hv hiR
    have hGi := (hG.1 i hi hiR e).2.2
    have hGb := (hG.2 i j hi hij hjR e).2
    have h1 : M.scale i * (M.oHat i e - M.oBar e) ≤ M.scale i * M.radO i e :=
      mul_le_mul_of_nonneg_left (by linarith) hs.le
    unfold oLowBlock rO
    exact max_le (by linarith) hoBlk.1
  rw [hsplit]
  unfold contVal
  have hTm : (0 : ℝ) ≤ (M.T : ℝ) - M.m i := (FiniteDetAux.T_sub_m_pos hv hiR).le
  have hjm : (0 : ℝ) ≤ (M.m j : ℝ) - M.m i := by
    have : (M.m i : ℝ) < M.m j := by exact_mod_cast hmij
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left hc hTm) (mul_le_mul_of_nonneg_left ho hjm)

/-! ## Theorem 1 (agreement), deterministic part -/

/-- On `𝒢ᵃ`, stopping at any checkpoint `1 ≤ i ≤ R` and deploying any ensemble certified there
meets the target. This is the argument of Theorem 1; it also covers the variant of Remark 1,
which changes the incumbent and the stopping rule but deploys a certified ensemble. -/
theorem agreement_of_certified (hv : M.Valid) (hG : M.GoodAgree) {i : ℕ} (hi : 1 ≤ i)
    (hiR : i ≤ M.R) {e : E} (he : M.certified i e) :
    M.α ≤ ((M.m i : ℝ) + ∑ t ∈ Finset.Ico (M.m i) M.T, M.a e t) / M.T := by
  have hmT := FiniteDetAux.m_lt_T hv hiR
  have hT : (0 : ℝ) < M.T := by exact_mod_cast FiniteDetAux.T_pos hv
  rw [le_div_iff₀ hT, FiniteDetAux.sum_eq_mul_avg _ hmT.le]
  have h1 := prop2_i_agree hv hG hi hiR e
  have h2 := (alphaRed_spec hv hiR).1
  have hTm := (FiniteDetAux.T_sub_m_pos hv hiR).le
  have h3 := mul_le_mul_of_nonneg_left (show M.alphaRed i ≤ M.aRem i e from he.trans h1) hTm
  change M.α * M.T ≤ M.m i + (M.T - M.m i) * M.aRem i e
  linarith

/-- On `𝒢ᵃ`, the algorithm meets the target: `A(m_τ, ê) ≥ α`, for any checkpoints fixed in advance
and any incumbent. -/
theorem agreement (hv : M.Valid) (hG : M.GoodAgree) (inc : ℕ → E) (hinc : M.IsIncumbent inc) :
    M.α ≤ M.Agr inc := by
  obtain ⟨h1, h2, -, -⟩ := tau_spec hv inc
  exact agreement_of_certified hv hG h1 h2 (hinc _ h1 h2).1

/-! ## Lemmas 2 and 3 -/

/-- Lemma 2 (exploration cap), first part: `m_τ ≤ m_R`, and the fully observed queries cost at most
`c_max m_τ` in total. -/
theorem lemma2 (hv : M.Valid) (inc : ℕ → E) :
    M.m (M.tau inc) ≤ M.m M.R ∧
      ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t ≤ M.cmax * M.m (M.tau inc) := by
  obtain ⟨-, h2, -, -⟩ := tau_spec hv inc
  refine ⟨FiniteDetAux.m_mono hv h2 le_rfl, ?_⟩
  have hmT := FiniteDetAux.m_lt_T hv h2
  calc ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t
      ≤ ∑ t ∈ Finset.range (M.m (M.tau inc)), M.cmax :=
        Finset.sum_le_sum fun t ht => hv.call_le t ((Finset.mem_range.mp ht).trans hmT)
    _ = M.cmax * M.m (M.tau inc) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Lemma 3 (stopping). -/
theorem lemma3 (hv : M.Valid) (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) {j : ℕ}
    (hj : j ∈ M.J (M.tau inc)) {e : E} (he : M.inL (M.tau inc) j e) (hne : e ≠ M.ehat inc) :
    ∑ t ∈ Finset.Ico (M.m (M.tau inc)) M.T, M.c (M.ehat inc) t ≤ M.stopVal inc (M.tau inc) ∧
      ((M.stopVal inc (M.tau inc) : ℝ) : WithTop ℝ) ≤ M.Cont inc (M.tau inc) j ∧
      M.Cont inc (M.tau inc) j ≤ ((M.Ccont (M.tau inc) j e : ℝ) : WithTop ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := tau_spec hv inc
  have hjJ := hv.J_sub _ _ hj
  refine ⟨?_, ?_, prop2_iii hv hG inc h1 hjJ.1 hjJ.2 he hne⟩
  · have hmT := FiniteDetAux.m_lt_T hv h2
    rw [FiniteDetAux.sum_eq_mul_avg _ hmT.le]
    unfold stopVal ehat
    exact mul_le_mul_of_nonneg_left (prop2_i_cost hv hG h1 h2 _).2 (FiniteDetAux.T_sub_m_pos hv h2).le
  · rcases h3 with h3 | h3
    · rw [h3] at hj
      exact absurd hj (Finset.notMem_empty _)
    · exact h3 j hj

end FiniteModel

end CertifiedEnsembles
