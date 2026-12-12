import CertifiedEnsembles.FiniteDet
import CertifiedEnsembles.Ladder

/-!
# Theorem 2 (worst-case regret), deterministic part

On the event `𝒢`, with the checkpoints of Section 4.3, the cost of the algorithm exceeds that of
the cheapest ensemble meeting the target with the margin `Γ` by at most
`m† c_max + 2T rad(c_max²/4, c_max; m†, T)`, and this bound is at most the explicit rate of the
theorem.
-/

open Real Finset

namespace CertifiedEnsembles

namespace FiniteModel

variable {E : Type*} [Fintype E] [DecidableEq E] {M : FiniteModel E}

/-- The margin `Γ = (1 + T/(T - m†)) rad(1/4, 1; m†, T)` of (12). -/
noncomputable def Gamma (M : FiniteModel E) (mdag : ℕ) : ℝ :=
  (1 + (M.T : ℝ) / ((M.T : ℝ) - mdag)) * rad M.D (1 / 4) 1 mdag M.T

namespace FiniteRegretAux

/-- A sum over a range of positions is the length of the range times the average. -/
theorem sum_eq_mul_avg (f : ℕ → ℝ) {lo hi : ℕ} (h : lo < hi) :
    ∑ t ∈ Finset.Ico lo hi, f t = ((hi : ℝ) - lo) * avg f lo hi := by
  have hne : ((hi : ℝ) - lo) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.ne')
  rw [avg, mul_div_cancel₀ _ hne]

/-- `e†` is certified at the last checkpoint: its lower bound is at least `a(e†) - Γ ≥ α ≥ α_R`. -/
theorem certified_R (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (edag : E) (hdag : M.α + M.Gamma mdag ≤ M.aBar edag) :
    M.certified M.R edag := by
  obtain ⟨hR1, -, -, -, hmR, -⟩ := hlad.basic
  have hRT : M.m M.R < M.T := hv.m_R_lt
  have hmR1 : 1 ≤ M.m M.R := by rw [hmR]; exact le_trans hlad.one_le_m1 hlad.m1_le
  have hαR := (alphaRed_spec hv (le_refl M.R)).2
  unfold certified
  by_cases htriv : edag = M.triv
  · rw [aLow, if_pos htriv]
    linarith [hv.α_lt_one]
  · rw [aLow, if_neg htriv]
    refine le_trans ?_ (le_max_left _ _)
    have habs := abs_le.1 (hG.1 M.R hR1 le_rfl edag).1
    have hvar : M.varA M.R edag ≤ 1 / 4 := by
      unfold varA
      nlinarith [sq_nonneg (M.aHat M.R edag - 1 / 2)]
    have hρ : 0 ≤ rho (M.m M.R) M.T := rho_nonneg hmR1 hRT.le
    have hradA : M.radA M.R edag ≤ rad M.D (1 / 4) 1 mdag M.T := by
      unfold radA
      rw [← hmR]
      exact rad_mono_var hv.D_nonneg hρ hvar
    have hRTr : (M.m M.R : ℝ) < M.T := by exact_mod_cast hRT
    have hscale0 : 0 ≤ M.scale M.R := div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hGam : M.Gamma mdag = rad M.D (1 / 4) 1 mdag M.T
        + M.scale M.R * rad M.D (1 / 4) 1 mdag M.T := by
      rw [Gamma, scale, hmR]
      ring
    have h1 : M.scale M.R * M.radA M.R edag ≤ M.scale M.R * rad M.D (1 / 4) 1 mdag M.T :=
      mul_le_mul_of_nonneg_left hradA hscale0
    linarith

/-- The core of Theorem 2: the bound holds for every `e†` with `a(e†) ≥ α + Γ`. -/
theorem thm2_core (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (edag : E)
    (hdag : M.α + M.Gamma mdag ≤ M.aBar edag) :
    M.Ctot inc - M.T * M.cBar edag
      ≤ mdag * M.cmax + 2 * M.T * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by
  obtain ⟨hR1, -, -, -, hmR, -⟩ := hlad.basic
  have hRT : M.m M.R < M.T := hv.m_R_lt
  have hT0 : 0 < M.T := lt_of_le_of_lt (Nat.zero_le _) hRT
  have hmR1 : 1 ≤ M.m M.R := by rw [hmR]; exact le_trans hlad.one_le_m1 hlad.m1_le
  have hcmax : 0 ≤ M.cmax :=
    le_trans (hv.c_nonneg M.triv 0 hT0) (le_trans (hv.c_le_call M.triv 0 hT0) (hv.call_le 0 hT0))
  have hD := hv.D_nonneg
  have hrad0 : 0 ≤ rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := rad_nonneg hD hcmax
  have hTr0 : (0 : ℝ) ≤ M.T := Nat.cast_nonneg _
  have hmc : (M.m M.R : ℝ) * M.cmax = mdag * M.cmax := by rw [hmR]
  -- The additional cost of full observation of `e†` over the first `k ≤ T` queries is at most
  -- `k c_max`.
  have hover : ∀ k ≤ M.T, ∑ t ∈ Finset.range k, M.call t - ∑ t ∈ Finset.range k, M.c edag t
      ≤ k * M.cmax := by
    intro k hk
    rw [← Finset.sum_sub_distrib]
    calc ∑ t ∈ Finset.range k, (M.call t - M.c edag t) ≤ ∑ _t ∈ Finset.range k, M.cmax := by
          apply Finset.sum_le_sum
          intro t ht
          have htT : t < M.T := lt_of_lt_of_le (Finset.mem_range.1 ht) hk
          linarith [hv.call_le t htT, hv.c_nonneg edag t htT]
      _ = k * M.cmax := by simp
  -- `T c(e†)` is the total cost of `e†`.
  have hTc : (M.T : ℝ) * M.cBar edag = ∑ t ∈ Finset.range M.T, M.c edag t := by
    rw [Finset.range_eq_Ico, sum_eq_mul_avg _ hT0, cBar, Nat.cast_zero, sub_zero]
  have hsplitT : ∀ k ≤ M.T, ∑ t ∈ Finset.range M.T, M.c edag t
      = ∑ t ∈ Finset.range k, M.c edag t + ∑ t ∈ Finset.Ico k M.T, M.c edag t :=
    fun k hk => (Finset.sum_range_add_sum_Ico _ hk).symm
  have hcert := certified_R hv hlad hG edag hdag
  obtain ⟨hτ1, hτR, -, -⟩ := tau_spec hv inc
  have hτm : M.m (M.tau inc) ≤ M.m M.R := (lemma2 hv inc).1
  have hτT : M.m (M.tau inc) ≤ M.T := le_trans hτm hRT.le
  have hCtot : M.Ctot inc = ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t
      + ∑ t ∈ Finset.Ico (M.m (M.tau inc)) M.T, M.c (M.ehat inc) t := rfl
  rw [hTc, hCtot]
  rcases lt_or_eq_of_le hτR with hlt | heq
  · -- The algorithm stops before the last checkpoint, which is then tested.
    have hRJ : M.R ∈ M.J (M.tau inc) := hlad.R_mem_J hlt
    have hL : M.inL (M.tau inc) M.R edag := prop2_ii hv hG hτ1 hlt le_rfl hcert
    by_cases hne : edag = M.ehat inc
    · -- The deployed ensemble is `e†`: the excess is the cost of the exploration.
      rw [← hne, hsplitT _ hτT]
      have h1 := hover _ hτT
      have hmle : (M.m (M.tau inc) : ℝ) ≤ mdag := by rw [← hmR]; exact_mod_cast hτm
      have h2 : (M.m (M.tau inc) : ℝ) * M.cmax ≤ mdag * M.cmax :=
        mul_le_mul_of_nonneg_right hmle hcmax
      have h3 : 0 ≤ 2 * (M.T : ℝ) * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by positivity
      linarith
    · -- Otherwise, Lemma 3 with `j = R` and `e = e†`.
      obtain ⟨h1, h2, h3⟩ := lemma3 hv hG inc hinc hRJ hL hne
      have h4 : M.stopVal inc (M.tau inc) ≤ M.Ccont (M.tau inc) M.R edag :=
        WithTop.coe_le_coe.1 (le_trans h2 h3)
      have hC : M.Ccont (M.tau inc) M.R edag
          = ∑ t ∈ Finset.Ico (M.m (M.tau inc)) (M.m M.R), M.call t
            + ∑ t ∈ Finset.Ico (M.m M.R) M.T, M.c edag t := rfl
      have hsplitR : ∑ t ∈ Finset.range (M.m M.R), M.call t
          = ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t
            + ∑ t ∈ Finset.Ico (M.m (M.tau inc)) (M.m M.R), M.call t :=
        (Finset.sum_range_add_sum_Ico _ hτm).symm
      rw [hsplitT _ hRT.le]
      have h5 := hover _ hRT.le
      have h6 : 0 ≤ 2 * (M.T : ℝ) * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by positivity
      linarith
  · -- The algorithm stops at the last checkpoint.
    have hehat : M.ehat inc = inc M.R := by rw [ehat, heq]
    rw [hehat, heq, hsplitT _ hRT.le]
    have hcup : M.cUp M.R (inc M.R) ≤ M.cUp M.R edag := (hinc M.R hR1 le_rfl).2 edag hcert
    have hc1 := (prop2_i_cost hv hG hR1 le_rfl (inc M.R)).2
    have hc2 := (prop2_i_cost hv hG hR1 le_rfl edag).1
    have hrem1 : ∑ t ∈ Finset.Ico (M.m M.R) M.T, M.c (inc M.R) t
        = ((M.T : ℝ) - M.m M.R) * M.cRem M.R (inc M.R) := sum_eq_mul_avg _ hRT
    have hrem2 : ∑ t ∈ Finset.Ico (M.m M.R) M.T, M.c edag t
        = ((M.T : ℝ) - M.m M.R) * M.cRem M.R edag := sum_eq_mul_avg _ hRT
    -- The width of the confidence interval for the cost of `e†`.
    have hwidth : M.cUp M.R edag - M.cLow M.R edag ≤ 2 * M.scale M.R * M.radC M.R edag := by
      have e1 := min_le_left (M.cHat M.R edag + M.scale M.R * M.radC M.R edag) M.cmax
      have e2 := le_max_left (M.cHat M.R edag - M.scale M.R * M.radC M.R edag) 0
      unfold cUp cLow
      linarith
    have hRTr : (M.m M.R : ℝ) < M.T := by exact_mod_cast hRT
    have hpos : (0 : ℝ) < (M.T : ℝ) - M.m M.R := by linarith
    have hscaleT : ((M.T : ℝ) - M.m M.R) * M.scale M.R = M.T := by
      rw [scale, mul_div_cancel₀ _ hpos.ne']
    have hvarC : M.varC M.R edag ≤ M.cmax ^ 2 / 4 := by
      have := svar_le_of_mem_Icc (f := M.c edag) (lo := 0) (hi := M.m M.R) (l := 0) (u := M.cmax)
        (by omega) (fun t ht => by
          have htT : t < M.T := lt_trans (Finset.mem_Ico.1 ht).2 hRT
          exact ⟨hv.c_nonneg edag t htT,
            le_trans (hv.c_le_call edag t htT) (hv.call_le t htT)⟩)
      rw [sub_zero] at this
      exact this
    have hρ : 0 ≤ rho (M.m M.R) M.T := rho_nonneg hmR1 hRT.le
    have hradC : M.radC M.R edag ≤ rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by
      unfold radC
      rw [← hmR]
      exact rad_mono_var hD hρ hvarC
    have hkey : ((M.T : ℝ) - M.m M.R) * M.cRem M.R (inc M.R)
        - ((M.T : ℝ) - M.m M.R) * M.cRem M.R edag
        ≤ 2 * M.T * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by
      have e1 : M.cRem M.R (inc M.R) - M.cRem M.R edag ≤ 2 * M.scale M.R * M.radC M.R edag := by
        linarith
      calc ((M.T : ℝ) - M.m M.R) * M.cRem M.R (inc M.R)
            - ((M.T : ℝ) - M.m M.R) * M.cRem M.R edag
          = ((M.T : ℝ) - M.m M.R) * (M.cRem M.R (inc M.R) - M.cRem M.R edag) := by ring
        _ ≤ ((M.T : ℝ) - M.m M.R) * (2 * M.scale M.R * M.radC M.R edag) :=
          mul_le_mul_of_nonneg_left e1 hpos.le
        _ = 2 * (((M.T : ℝ) - M.m M.R) * M.scale M.R) * M.radC M.R edag := by ring
        _ = 2 * M.T * M.radC M.R edag := by rw [hscaleT]
        _ ≤ 2 * M.T * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T :=
          mul_le_mul_of_nonneg_left hradC (by positivity)
    have h5 := hover _ hRT.le
    linarith

end FiniteRegretAux

/-- Theorem 2, first inequality, on `𝒢`: `e†` is any minimizer of `c(e)` over the ensembles with
`a(e) ≥ α + Γ`. -/
theorem thm2_det (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (edag : E)
    (hdag : M.α + M.Gamma mdag ≤ M.aBar edag)
    (hdagmin : ∀ e, M.α + M.Gamma mdag ≤ M.aBar e → M.cBar edag ≤ M.cBar e) :
    M.Ctot inc - M.T * M.cBar edag
      ≤ mdag * M.cmax + 2 * M.T * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by
  -- The bound holds for every `e†` with `a(e†) ≥ α + Γ`: the minimality `hdagmin` only identifies
  -- `e†` in the statement and is not needed in the proof.
  have _ := hdagmin
  exact FiniteRegretAux.thm2_core hv hlad hG inc hinc edag hdag

/-- Theorem 2, last sentence: if `a(e⋆) ≥ α + Γ` for a cheapest feasible ensemble `e⋆`, the same
bound holds for the regret `C_tot - T c(e⋆)`. -/
theorem thm2_reg (hv : M.Valid) {β : ℝ} {m1 mdag : ℕ} (hlad : IsLadder M.R M.m M.J β m1 mdag)
    (hG : M.Good) (inc : ℕ → E) (hinc : M.IsIncumbent inc) (estar : E)
    (hstar_min : ∀ e, M.α ≤ M.aBar e → M.cBar estar ≤ M.cBar e)
    (hmargin : M.α + M.Gamma mdag ≤ M.aBar estar) :
    M.Ctot inc - M.T * M.cBar estar
      ≤ mdag * M.cmax + 2 * M.T * rad M.D (M.cmax ^ 2 / 4) M.cmax mdag M.T := by
  -- `Γ ≥ 0`, so `e⋆` is also a cheapest ensemble meeting the target with the margin `Γ`.
  obtain ⟨-, -, -, -, hmR, -⟩ := hlad.basic
  have hRT : (M.m M.R : ℝ) < M.T := by exact_mod_cast hv.m_R_lt
  rw [hmR] at hRT
  have hΓ : 0 ≤ M.Gamma mdag :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (by linarith)))
      (rad_nonneg hv.D_nonneg zero_le_one)
  exact thm2_det hv hlad hG inc hinc estar hmargin
    (fun e he => hstar_min e (by linarith))

end FiniteModel

/-- Theorem 2, second inequality: the explicit rate, for `m† = ⌈λ (T² D)^{1/3}⌉ ≤ T`. -/
theorem thm2_rate {T : ℕ} {D lam cmax : ℝ} (hD : 0 < D) (hlam : 0 < lam) (hc : 0 ≤ cmax)
    (hcap1 : 1 ≤ capOf lam T D) (hcapT : capOf lam T D ≤ T) :
    (capOf lam T D : ℝ) * cmax + 2 * T * rad D (cmax ^ 2 / 4) cmax (capOf lam T D) T
      ≤ cmax * ((lam + Real.sqrt (2 / lam)) * ((T : ℝ) ^ 2 * D) ^ ((1 : ℝ) / 3)
          + 9 / lam * ((T : ℝ) * D ^ 2) ^ ((1 : ℝ) / 3) + 1) := by
  have hT1 : 1 ≤ T := le_trans hcap1 hcapT
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT1
  have hmle : (capOf lam T D : ℝ) ≤ lam * ((T : ℝ) ^ 2 * D) ^ ((1 : ℝ) / 3) + 1 :=
    capOf_le hlam.le hTr.le hD.le
  have hmge : lam * ((T : ℝ) ^ 2 * D) ^ ((1 : ℝ) / 3) ≤ (capOf lam T D : ℝ) := Nat.le_ceil _
  have hρ1 : rho (capOf lam T D) T ≤ 1 := rho_le_one hcap1 hcapT
  have hρ0 : 0 ≤ rho (capOf lam T D) T := rho_nonneg hcap1 hcapT
  have hκ := two_kappa_lt_nine
  have hκ0 := kappa_pos
  set m : ℕ := capOf lam T D with hm
  set y := ((T : ℝ) ^ 2 * D) ^ ((1 : ℝ) / 3) with hy
  set z := ((T : ℝ) * D ^ 2) ^ ((1 : ℝ) / 3) with hz
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hz0 : 0 ≤ z := Real.rpow_nonneg (by positivity) _
  -- `y³ = T² D` and `y z = T D`.
  have hy3 : y ^ 3 = (T : ℝ) ^ 2 * D := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hyz : y * z = (T : ℝ) * D := by
    rw [hy, hz, ← Real.mul_rpow (by positivity) (by positivity)]
    have : (T : ℝ) ^ 2 * D * ((T : ℝ) * D ^ 2) = ((T : ℝ) * D) ^ 3 := by ring
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hly : 0 < lam * y := mul_pos hlam hy0
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hly hmge
  -- The variance term: `2T √(2ρ (c²/4) D/m) ≤ c √(2/λ) y`.
  have hsq : 2 * (T : ℝ) * Real.sqrt (2 * rho m T * (cmax ^ 2 / 4) * D / m)
      ≤ cmax * Real.sqrt (2 / lam) * y := by
    have hX : 0 ≤ 2 * rho m T * (cmax ^ 2 / 4) * D / m := by positivity
    have h2l : 0 ≤ 2 / lam := by positivity
    have hL0 : 0 ≤ 2 * (T : ℝ) * Real.sqrt (2 * rho m T * (cmax ^ 2 / 4) * D / m) := by
      positivity
    have hR0 : 0 ≤ cmax * Real.sqrt (2 / lam) * y := by positivity
    refine (sq_le_sq₀ hL0 hR0).1 ?_
    have hL2 : (2 * (T : ℝ) * Real.sqrt (2 * rho m T * (cmax ^ 2 / 4) * D / m)) ^ 2
        = 2 * rho m T * cmax ^ 2 * y ^ 3 / m := by
      rw [mul_pow, Real.sq_sqrt hX, hy3]
      ring
    have hR2 : (cmax * Real.sqrt (2 / lam) * y) ^ 2 = cmax ^ 2 * (2 / lam) * y ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h2l]
    rw [hL2, hR2, div_le_iff₀ hm0]
    have e1 : cmax ^ 2 * (2 / lam) * y ^ 2 * (lam * y) = 2 * cmax ^ 2 * y ^ 3 := by
      field_simp
    have e2 : cmax ^ 2 * (2 / lam) * y ^ 2 * (lam * y) ≤ cmax ^ 2 * (2 / lam) * y ^ 2 * m :=
      mul_le_mul_of_nonneg_left hmge (by positivity)
    have e3 : 2 * rho m T * cmax ^ 2 * y ^ 3 ≤ 2 * cmax ^ 2 * y ^ 3 := by
      have : 0 ≤ cmax ^ 2 * y ^ 3 := by positivity
      nlinarith
    linarith
  -- The range term: `2T κ c D/m ≤ c (9/λ) z`.
  have hlin : 2 * (T : ℝ) * (kappa * cmax * D / m) ≤ cmax * (9 / lam * z) := by
    have e1 : kappa * cmax * D / m ≤ kappa * cmax * D / (lam * y) :=
      div_le_div_of_nonneg_left (by positivity) hly hmge
    have e2 : 2 * (T : ℝ) * (kappa * cmax * D / (lam * y)) = 2 * kappa * (cmax * z) / lam := by
      rw [show 2 * (T : ℝ) * (kappa * cmax * D / (lam * y))
          = 2 * kappa * cmax * ((T : ℝ) * D) / (lam * y) by ring, ← hyz]
      field_simp
    have e3 : 2 * kappa * (cmax * z) / lam ≤ 9 * (cmax * z) / lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ.le (by positivity)) hlam.le
    have e4 : 9 * (cmax * z) / lam = cmax * (9 / lam * z) := by ring
    calc 2 * (T : ℝ) * (kappa * cmax * D / m)
        ≤ 2 * (T : ℝ) * (kappa * cmax * D / (lam * y)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = 2 * kappa * (cmax * z) / lam := e2
      _ ≤ 9 * (cmax * z) / lam := e3
      _ = cmax * (9 / lam * z) := e4
  have hexp : (m : ℝ) * cmax ≤ (lam * y + 1) * cmax := mul_le_mul_of_nonneg_right hmle hc
  rw [rad]
  have : cmax * ((lam + Real.sqrt (2 / lam)) * y + 9 / lam * z + 1)
      = (lam * y + 1) * cmax + cmax * Real.sqrt (2 / lam) * y + cmax * (9 / lam * z) := by ring
  rw [this]
  nlinarith

end CertifiedEnsembles
