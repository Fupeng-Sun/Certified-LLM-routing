import CertifiedEnsembles.DiscMarkov
import CertifiedEnsembles.LowerFinite

/-!
# Lower bounds on the discounted stream (Lemma B.4, Proposition B.2(c), Proposition B.1)

The two-point instances of Lemma B.4 draw the agreement indicator of `e = ({1}, 1)` i.i.d. from the
Bernoulli distribution with success probability `q_± = α ± 2Δ`; the benchmark model answers `0` at
cost `c_max` and the candidate model costs nothing. A query is its data `Obs2`, and a procedure is a
`DiscProcedure Ens2 Obs2 Ω`.

The lower bounds are first proved under the hypothesis that the procedure deploys `e` on `I_-`
with probability at most `δ`, which is the only way in which safety enters their proofs; uniform
safety gives this hypothesis (Lemma B.4(2)) and so does realized safety with `2δ` in place of `δ`
(Proposition B.2(c)).
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace CertifiedEnsembles

namespace Lower

/-- An encoding of the answers, which makes `Obs2` a measurable space. -/
def encOpt : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

instance : MeasurableSpace Obs2 :=
  MeasurableSpace.comap (fun o : Obs2 => (encOpt o.y0, encOpt o.y1, o.c0, o.c1)) inferInstance

/-- The population of a two-model instance with law `L`: a query is its data. -/
abbrev pop2 (L : Measure Obs2) : DiscPopulation Ens2 Obs2 := ⟨L, Ens2.triv, agree, cost, call⟩

/-- `q` clipped to `[0, 1]`. -/
noncomputable def clip01 (q : ℝ) : ℝ := max 0 (min q 1)

/-- The law of a query of the two-point instance with agreement probability `q ∈ [0, 1]`. -/
noncomputable def hardLaw (q cmax : ℝ) : Measure Obs2 :=
  ENNReal.ofReal (clip01 q) • Measure.dirac ⟨some false, some false, cmax, 0⟩
    + ENNReal.ofReal (1 - clip01 q) • Measure.dirac ⟨some false, some true, cmax, 0⟩

namespace DiscAux

/-! ### Auxiliary results: measurability on `Obs2` and the law `hardLaw` -/

/-- The encoding of a query. -/
def enc (o : Obs2) : ℕ × ℕ × ℝ × ℝ := (encOpt o.y0, encOpt o.y1, o.c0, o.c1)

theorem measurable_enc : Measurable enc := Measurable.of_comap_le le_rfl

theorem encOpt_injective : Function.Injective encOpt := by
  intro a b h
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [encOpt]

theorem enc_injective : Function.Injective enc := by
  rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
  simp only [enc, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [encOpt_injective h0, encOpt_injective h1, h2, h3]

instance : MeasurableSingletonClass Obs2 := by
  constructor
  intro o
  have : ({o} : Set Obs2) = enc ⁻¹' {enc o} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => h ▸ rfl, fun h => enc_injective h⟩
  rw [this]
  exact measurable_enc (measurableSet_singleton _)

theorem measurable_y01 : Measurable (fun o : Obs2 => (encOpt o.y0, encOpt o.y1)) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp measurable_enc

theorem measurable_c0 : Measurable (fun o : Obs2 => o.c0) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_enc

theorem measurable_c1 : Measurable (fun o : Obs2 => o.c1) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_enc

theorem measurableSet_y1_none : MeasurableSet {o : Obs2 | o.y1 = none} := by
  have : {o : Obs2 | o.y1 = none}
      = (fun o : Obs2 => (encOpt o.y0, encOpt o.y1)) ⁻¹' {x | x.2 = 0} := by
    ext o
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact encOpt_injective (h.trans rfl)
  rw [this]
  exact measurable_y01 (measurableSet_eq_fun measurable_snd measurable_const)

theorem measurable_agree (e : Ens2) : Measurable (agree e) := by
  cases e with
  | triv => exact measurable_const
  | cand =>
    have : agree Ens2.cand
        = (fun x : ℕ × ℕ => if x.2 = 0 then (1 : ℝ) else if x.1 = x.2 then 1 else 0)
          ∘ (fun o : Obs2 => (encOpt o.y0, encOpt o.y1)) := by
      funext o
      rcases o with ⟨y0, y1, c0, c1⟩
      rcases y0 with _ | _ | _ <;> rcases y1 with _ | _ | _ <;> simp [agree, encOpt]
    rw [this]
    exact (measurable_of_countable _).comp measurable_y01

theorem measurable_cost (e : Ens2) : Measurable (cost e) := by
  cases e with
  | triv => exact measurable_c0
  | cand =>
    show Measurable (fun o : Obs2 => o.c1 + if o.y1 = none then o.c0 else 0)
    exact measurable_c1.add (Measurable.ite measurableSet_y1_none measurable_c0 measurable_const)

theorem measurable_call : Measurable call := measurable_c0.add measurable_c1

theorem agree_bin (e : Ens2) (o : Obs2) : agree e o = 0 ∨ agree e o = 1 := by
  cases e with
  | triv => right; rfl
  | cand =>
    simp only [agree]
    split
    · right; rfl
    · split_ifs <;> simp

/-- The two support points of `hardLaw`. -/
def pt1 (cmax : ℝ) : Obs2 := ⟨some false, some false, cmax, 0⟩
def pt2 (cmax : ℝ) : Obs2 := ⟨some false, some true, cmax, 0⟩

theorem clip01_nonneg (q : ℝ) : 0 ≤ clip01 q := le_max_left _ _

theorem clip01_le_one (q : ℝ) : clip01 q ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clip01_of_mem {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : clip01 q = q := by
  simp [clip01, h0, h1]

theorem hardLaw_univ (q cmax : ℝ) : hardLaw q cmax Set.univ = 1 := by
  simp only [hardLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (clip01_nonneg q) (by linarith [clip01_le_one q])]
  simp

theorem hardLaw_ae (q cmax : ℝ) :
    ∀ᵐ o ∂(hardLaw q cmax), o = pt1 cmax ∨ o = pt2 cmax := by
  have hm : MeasurableSet {o : Obs2 | o = pt1 cmax ∨ o = pt2 cmax} :=
    (measurableSet_singleton _).union (measurableSet_singleton _)
  have hL : hardLaw q cmax = ENNReal.ofReal (clip01 q) • Measure.dirac (pt1 cmax)
      + ENNReal.ofReal (1 - clip01 q) • Measure.dirac (pt2 cmax) := rfl
  rw [hL, ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure ((ae_dirac_iff hm).2 (Or.inl rfl)) _
  · exact Measure.ae_smul_measure ((ae_dirac_iff hm).2 (Or.inr rfl)) _

theorem integral_hardLaw (q cmax : ℝ) (f : Obs2 → ℝ) :
    ∫ o, f o ∂(hardLaw q cmax) = clip01 q * f (pt1 cmax) + (1 - clip01 q) * f (pt2 cmax) := by
  have h1 : Integrable f (ENNReal.ofReal (clip01 q) • Measure.dirac (pt1 cmax)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - clip01 q) • Measure.dirac (pt2 cmax)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hL : hardLaw q cmax = ENNReal.ofReal (clip01 q) • Measure.dirac (pt1 cmax)
      + ENNReal.ofReal (1 - clip01 q) • Measure.dirac (pt2 cmax) := rfl
  rw [hL, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (clip01_nonneg q),
    ENNReal.toReal_ofReal (by linarith [clip01_le_one q])]
  simp [smul_eq_mul]

theorem hardLaw_apply (q cmax : ℝ) (S : Set Obs2) :
    hardLaw q cmax S = ENNReal.ofReal (clip01 q) * S.indicator 1 (pt1 cmax)
      + ENNReal.ofReal (1 - clip01 q) * S.indicator 1 (pt2 cmax) := by
  show (ENNReal.ofReal (clip01 q) • Measure.dirac (pt1 cmax)
    + ENNReal.ofReal (1 - clip01 q) • Measure.dirac (pt2 cmax)) S = _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  rfl

theorem hardLaw_agree (q cmax : ℝ) (b : Bool) :
    (hardLaw q cmax {o | agree Ens2.cand o = if b then 1 else 0}).toReal
      = if b then clip01 q else 1 - clip01 q := by
  rw [hardLaw_apply]
  have h1 : 0 ≤ 1 - clip01 q := by linarith [clip01_le_one q]
  cases b
  · have hp1 : pt1 cmax ∉ {o | agree Ens2.cand o = if false = true then 1 else 0} := by
      simp [agree, pt1]
    have hp2 : pt2 cmax ∈ {o | agree Ens2.cand o = if false = true then 1 else 0} := by
      simp [agree, pt2]
    rw [Set.indicator_of_notMem hp1, Set.indicator_of_mem hp2]
    simp [ENNReal.toReal_ofReal h1]
  · have hp1 : pt1 cmax ∈ {o | agree Ens2.cand o = if true = true then 1 else 0} := by
      simp [agree, pt1]
    have hp2 : pt2 cmax ∉ {o | agree Ens2.cand o = if true = true then 1 else 0} := by
      simp [agree, pt2]
    rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem hp2]
    simp [ENNReal.toReal_ofReal (clip01_nonneg q)]

theorem cμ_hardLaw (q cmax : ℝ) (e : Ens2) :
    (pop2 (hardLaw q cmax)).cμ e = if e = Ens2.cand then 0 else cmax := by
  show ∫ o, cost e o ∂(hardLaw q cmax) = _
  rw [integral_hardLaw]
  cases e
  · simp [cost, pt1, pt2]; ring
  · simp [cost, pt1, pt2]

theorem aμ_hardLaw_cand (q cmax : ℝ) : (pop2 (hardLaw q cmax)).aμ Ens2.cand = clip01 q := by
  show ∫ o, agree Ens2.cand o ∂(hardLaw q cmax) = _
  rw [integral_hardLaw]
  simp [agree, pt1, pt2]

theorem aμ_hardLaw_triv (q cmax : ℝ) : (pop2 (hardLaw q cmax)).aμ Ens2.triv = 1 := by
  show ∫ o, agree Ens2.triv o ∂(hardLaw q cmax) = _
  rw [integral_hardLaw]
  simp [agree]

/-! ### Auxiliary results: the regret as a function of the decision -/

theorem tsum_lt_stop {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (M : ℕ∞) :
    (∑' t : ℕ, if (t : ℕ∞) < M then γ ^ t * c else 0)
      = if M = ⊤ then c * (1 / (1 - γ)) else c * ((1 - γ ^ M.toNat) * (1 / (1 - γ))) := by
  induction M using ENat.recTopCoe with
  | top =>
    simp only [ENat.coe_lt_top, if_true]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0.le hγ1, one_div, mul_comm]
  | coe n =>
    simp only [Nat.cast_lt, ENat.coe_ne_top, if_false, ENat.toNat_coe]
    rw [tsum_eq_sum (s := Finset.range n) (fun t ht => by
      simp only [Finset.mem_range] at ht
      simp [ht])]
    rw [Finset.sum_congr rfl (fun t ht => if_pos (Finset.mem_range.1 ht)), ← Finset.sum_mul,
      geom_sum_eq hγ1.ne]
    have h1 : (1 - γ) ≠ 0 := by linarith
    have h2 : (γ - 1) ≠ 0 := by linarith
    field_simp
    ring

/-- The regret on the two-point instance as a function of the decision `(M, ê)`, on the event that
every query takes one of the two values of `hardLaw`. -/
noncomputable def regFun (γ cmax : ℝ) (M : ℕ∞) (e : Ens2) : ℝ :=
  if M = ⊤ then cmax * (1 / (1 - γ))
  else cmax * ((1 - γ ^ M.toNat) * (1 / (1 - γ)))
    + γ ^ M.toNat * (1 / (1 - γ)) * (if e = Ens2.cand then 0 else cmax)

theorem regFun_ge {γ cmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ cmax) (m : ℕ) (M : ℕ∞)
    (e : Ens2) (hE : ¬ (M < m ∧ e = Ens2.cand)) :
    cmax * ((1 - γ ^ m) * (1 / (1 - γ))) ≤ regFun γ cmax M e := by
  have hH : 0 < 1 / (1 - γ) := by apply div_pos one_pos; linarith
  have hγm : 0 ≤ γ ^ m := pow_nonneg hγ0.le m
  unfold regFun
  induction M using ENat.recTopCoe with
  | top =>
    simp only [if_true]
    have : (1 - γ ^ m) * (1 / (1 - γ)) ≤ 1 / (1 - γ) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hc
  | coe n =>
    simp only [ENat.coe_ne_top, if_false, ENat.toNat_coe]
    have hγn : 0 ≤ γ ^ n := pow_nonneg hγ0.le n
    cases e with
    | cand =>
      have hnm : m ≤ n := by
        by_contra h
        exact hE ⟨by exact_mod_cast not_le.1 h, rfl⟩
      have hpow : γ ^ n ≤ γ ^ m := pow_le_pow_of_le_one hγ0.le hγ1.le hnm
      simp only [if_true, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_left _ hc
      apply mul_le_mul_of_nonneg_right _ hH.le
      linarith
    | triv =>
      simp only [reduceCtorEq, if_false]
      have : cmax * ((1 - γ ^ n) * (1 / (1 - γ))) + γ ^ n * (1 / (1 - γ)) * cmax
          = cmax * (1 / (1 - γ)) := by ring
      rw [this]
      have : (1 - γ ^ m) * (1 / (1 - γ)) ≤ 1 / (1 - γ) := by nlinarith
      exact mul_le_mul_of_nonneg_left this hc

theorem regFun_nonneg {γ cmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ cmax) (M : ℕ∞)
    (e : Ens2) : 0 ≤ regFun γ cmax M e := by
  have hH : 0 < 1 / (1 - γ) := by apply div_pos one_pos; linarith
  unfold regFun
  split_ifs with h1 h2
  · positivity
  · have : γ ^ M.toNat ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have : 0 ≤ 1 - γ ^ M.toNat := by linarith
    simp only [mul_zero, add_zero]
    positivity
  · have : γ ^ M.toNat ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have : 0 ≤ 1 - γ ^ M.toNat := by linarith
    positivity

theorem regFun_le {γ cmax : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ cmax) (M : ℕ∞)
    (e : Ens2) : regFun γ cmax M e ≤ cmax * (1 / (1 - γ)) := by
  have hH : 0 < 1 / (1 - γ) := by apply div_pos one_pos; linarith
  unfold regFun
  split_ifs with h1 h2
  · exact le_rfl
  · have : 0 ≤ γ ^ M.toNat := pow_nonneg hγ0.le _
    simp only [mul_zero, add_zero]
    nlinarith [mul_nonneg hc (mul_nonneg this hH.le)]
  · have : 0 ≤ γ ^ M.toNat := pow_nonneg hγ0.le _
    have : cmax * ((1 - γ ^ M.toNat) * (1 / (1 - γ))) + γ ^ M.toNat * (1 / (1 - γ)) * cmax
        = cmax * (1 / (1 - γ)) := by ring
    exact this.le

end DiscAux

instance hardLaw_isProb (q cmax : ℝ) : IsProbabilityMeasure (hardLaw q cmax) := by
  exact ⟨DiscAux.hardLaw_univ q cmax⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform `δ`-safety on the discounted stream: `Pr(a(ê) ≥ α) ≥ 1 - δ` for every law of the
queries with nonnegative and bounded costs (a procedure that never stops counts as safe). -/
def DiscUniformlySafe (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) (α δ : ℝ) : Prop :=
  ∀ (L : Measure Obs2) [IsProbabilityMeasure L],
    (∃ C : ℝ, ∀ᵐ o ∂L, 0 ≤ o.c0 ∧ 0 ≤ o.c1 ∧ call o ≤ C) →
    1 - δ ≤ ((pop2 L).stream.prod ν).real
      {p | A.stopTime p.1 p.2 = ⊤ ∨ α ≤ (pop2 L).aμ (A.ehat p.1 p.2)}

/-- Uniform `(α, δ)`-realized safety: `Pr(A_γ ≥ α) ≥ 1 - δ` for every law of the queries with
nonnegative and bounded costs (a procedure that never stops counts as safe). -/
def DiscRealizedSafe (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) (γ α δ : ℝ) : Prop :=
  ∀ (L : Measure Obs2) [IsProbabilityMeasure L],
    (∃ C : ℝ, ∀ᵐ o ∂L, 0 ≤ o.c0 ∧ 0 ≤ o.c1 ∧ call o ≤ C) →
    1 - δ ≤ ((pop2 L).stream.prod ν).real
      {p | A.stopTime p.1 p.2 = ⊤ ∨ α ≤ (pop2 L).Agam γ A p.1 p.2}

/-- The event `E_m = {M < m and the procedure deploys e}`. -/
def discEm (A : DiscProcedure Ens2 Obs2 Ω) (m : ℕ) (p : (ℕ → Obs2) × Ω) : Prop :=
  A.stopTime p.1 p.2 < m ∧ A.ehat p.1 p.2 = Ens2.cand

/-- The event that the procedure stops and deploys `e`. -/
def deploysCand (A : DiscProcedure Ens2 Obs2 Ω) (p : (ℕ → Obs2) × Ω) : Prop :=
  A.stopTime p.1 p.2 < ⊤ ∧ A.ehat p.1 p.2 = Ens2.cand

/-- `Λ'_α = 64/(α(1-α))`. -/
noncomputable def LambdaAlpha' (α : ℝ) : ℝ := 64 / (α * (1 - α))

/-- The regret `Reg_γ = J_γ - H c(e⋆)` on the instance with agreement probability `q` and
`e⋆ = e`. -/
noncomputable def regDisc (A : DiscProcedure Ens2 Obs2 Ω) (γ q cmax : ℝ) (p : (ℕ → Obs2) × Ω) : ℝ :=
  (pop2 (hardLaw q cmax)).Jgam γ A p.1 p.2 - 1 / (1 - γ) * (pop2 (hardLaw q cmax)).cμ Ens2.cand

namespace DiscAux

/-! ### Auxiliary results: stopping times, decisions and events -/

variable {E Z : Type*} [MeasurableSpace Z]

theorem stopTime_eq_coe_iff (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) (n : ℕ) :
    A.stopTime ω w = n ↔ (∀ k < n, A.dec k ω w = none) ∧ A.dec n ω w ≠ none := by
  classical
  unfold DiscProcedure.stopTime
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    simp only [ne_eq, not_not]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · simp only [ENat.top_ne_coe, false_iff, not_and]
    intro _ hn
    exact h ⟨n, hn⟩

theorem stopTime_eq_top_iff (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) :
    A.stopTime ω w = ⊤ ↔ ∀ k, A.dec k ω w = none := by
  classical
  unfold DiscProcedure.stopTime
  split_ifs with h
  · simp only [ENat.coe_ne_top, false_iff, not_forall]
    exact h
  · simp only [true_iff]
    intro k
    by_contra hk
    exact h ⟨k, hk⟩

theorem dec_stopTime (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) (n : ℕ)
    (h : A.stopTime ω w = n) : A.dec n ω w = some (A.ehat ω w) := by
  classical
  have hn := (stopTime_eq_coe_iff A ω w n).1 h
  have hex : ∃ m, A.dec m ω w ≠ none := ⟨n, hn.2⟩
  have hfind : Nat.find hex = n := by
    rw [Nat.find_eq_iff]
    exact ⟨hn.2, fun k hk => by simpa using hn.1 k hk⟩
  unfold DiscProcedure.ehat
  rw [dif_pos hex]
  rw [hfind]
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hn.2
  rw [he]
  rfl

theorem stopTime_eq_and_ehat_iff (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) (n : ℕ) (e : E) :
    (A.stopTime ω w = n ∧ A.ehat ω w = e)
      ↔ (∀ k < n, A.dec k ω w = none) ∧ A.dec n ω w = some e := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨((stopTime_eq_coe_iff A ω w n).1 h1).1, ?_⟩
    rw [dec_stopTime A ω w n h1, h2]
  · rintro ⟨h1, h2⟩
    have hs : A.stopTime ω w = n := (stopTime_eq_coe_iff A ω w n).2 ⟨h1, by simp [h2]⟩
    refine ⟨hs, ?_⟩
    have := dec_stopTime A ω w n hs
    rw [h2] at this
    exact (Option.some_injective _ this).symm

theorem stopTime_lt_top_iff (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) :
    A.stopTime ω w < ⊤ ↔ ∃ n : ℕ, A.stopTime ω w = n := by
  constructor
  · intro h
    exact ⟨(A.stopTime ω w).toNat, (ENat.coe_toNat h.ne).symm⟩
  · rintro ⟨n, hn⟩
    rw [hn]
    exact ENat.coe_lt_top n

theorem deploysCand_iff (A : DiscProcedure Ens2 Obs2 Ω) (p : (ℕ → Obs2) × Ω) :
    deploysCand A p
      ↔ ∃ n : ℕ, (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some Ens2.cand := by
  unfold deploysCand
  rw [stopTime_lt_top_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, he⟩
    exact ⟨n, (stopTime_eq_and_ehat_iff A p.1 p.2 n _).1 ⟨hn, he⟩⟩
  · rintro ⟨n, hn⟩
    have := (stopTime_eq_and_ehat_iff A p.1 p.2 n _).2 hn
    exact ⟨⟨n, this.1⟩, this.2⟩

theorem discEm_iff (A : DiscProcedure Ens2 Obs2 Ω) (m : ℕ) (p : (ℕ → Obs2) × Ω) :
    discEm A m p
      ↔ ∃ n < m, (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some Ens2.cand := by
  unfold discEm
  constructor
  · rintro ⟨hlt, he⟩
    have hfin : A.stopTime p.1 p.2 < ⊤ := lt_of_lt_of_le hlt le_top
    obtain ⟨n, hn⟩ := (stopTime_lt_top_iff A p.1 p.2).1 hfin
    refine ⟨n, ?_, (stopTime_eq_and_ehat_iff A p.1 p.2 n _).1 ⟨hn, he⟩⟩
    rw [hn] at hlt
    exact_mod_cast hlt
  · rintro ⟨n, hnm, hn⟩
    have := (stopTime_eq_and_ehat_iff A p.1 p.2 n _).2 hn
    refine ⟨?_, this.2⟩
    rw [this.1]
    exact_mod_cast hnm

theorem discEm_deploysCand (A : DiscProcedure Ens2 Obs2 Ω) (m : ℕ) (p : (ℕ → Obs2) × Ω)
    (h : discEm A m p) : deploysCand A p :=
  ⟨lt_of_lt_of_le h.1 le_top, h.2⟩

theorem measurableSet_stop_eq (A : DiscProcedure E Z Ω) (n : ℕ) (e : E) :
    MeasurableSet
      {p : (ℕ → Z) × Ω | (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some e} := by
  have : {p : (ℕ → Z) × Ω | (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some e}
      = (⋂ k ∈ Finset.range n, {p | A.dec k p.1 p.2 = none}) ∩ {p | A.dec n p.1 p.2 = some e} := by
    ext p
    simp
  rw [this]
  exact (Finset.measurableSet_biInter _ fun k _ => A.meas k none).inter (A.meas n (some e))

theorem measurableSet_deploysCand (A : DiscProcedure Ens2 Obs2 Ω) :
    MeasurableSet {p | deploysCand A p} := by
  have : {p | deploysCand A p} = ⋃ n : ℕ,
      {p : (ℕ → Obs2) × Ω | (∀ k < n, A.dec k p.1 p.2 = none)
        ∧ A.dec n p.1 p.2 = some Ens2.cand} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact deploysCand_iff A p
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_stop_eq A n _

theorem measurableSet_discEm (A : DiscProcedure Ens2 Obs2 Ω) (m : ℕ) :
    MeasurableSet {p | discEm A m p} := by
  have : {p | discEm A m p} = ⋃ n ∈ Finset.range m,
      {p : (ℕ → Obs2) × Ω | (∀ k < n, A.dec k p.1 p.2 = none)
        ∧ A.dec n p.1 p.2 = some Ens2.cand} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact discEm_iff A m p
  rw [this]
  exact Finset.measurableSet_biUnion _ fun n _ => measurableSet_stop_eq A n _

theorem measurable_stopTime (A : DiscProcedure E Z Ω) :
    Measurable (fun p : (ℕ → Z) × Ω => A.stopTime p.1 p.2) := by
  apply measurable_to_countable'
  intro x
  induction x using ENat.recTopCoe with
  | top =>
    have : (fun p : (ℕ → Z) × Ω => A.stopTime p.1 p.2) ⁻¹' {⊤}
        = ⋂ k : ℕ, {p | A.dec k p.1 p.2 = none} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact stopTime_eq_top_iff A p.1 p.2
    rw [this]
    exact MeasurableSet.iInter fun k => A.meas k none
  | coe n =>
    have : (fun p : (ℕ → Z) × Ω => A.stopTime p.1 p.2) ⁻¹' {(n : ℕ∞)}
        = (⋂ k ∈ Finset.range n, {p | A.dec k p.1 p.2 = none}) ∩ {p | A.dec n p.1 p.2 = none}ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_setOf_eq, Set.mem_compl_iff]
      exact stopTime_eq_coe_iff A p.1 p.2 n
    rw [this]
    exact (Finset.measurableSet_biInter _ fun k _ => A.meas k none).inter (A.meas n none).compl

theorem measurableSet_ehat_eq (A : DiscProcedure E Z Ω) (e : E) :
    MeasurableSet {p : (ℕ → Z) × Ω | A.ehat p.1 p.2 = e} := by
  classical
  have : {p : (ℕ → Z) × Ω | A.ehat p.1 p.2 = e}
      = (⋃ n : ℕ,
          {p : (ℕ → Z) × Ω | (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some e})
        ∪ ({p | A.stopTime p.1 p.2 = ⊤} ∩ {_p | A.dflt = e}) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      by_cases hs : A.stopTime p.1 p.2 = ⊤
      · right
        refine ⟨hs, ?_⟩
        rw [← h]
        unfold DiscProcedure.ehat
        rw [dif_neg]
        rintro ⟨k, hk⟩
        exact hk ((stopTime_eq_top_iff A p.1 p.2).1 hs k)
      · left
        obtain ⟨n, hn⟩ := (stopTime_lt_top_iff A p.1 p.2).1 (lt_top_iff_ne_top.2 hs)
        exact ⟨n, (stopTime_eq_and_ehat_iff A p.1 p.2 n e).1 ⟨hn, h⟩⟩
    · rintro (⟨n, hn⟩ | ⟨hs, hd⟩)
      · exact ((stopTime_eq_and_ehat_iff A p.1 p.2 n e).2 hn).2
      · rw [← hd]
        unfold DiscProcedure.ehat
        rw [dif_neg]
        rintro ⟨k, hk⟩
        exact hk ((stopTime_eq_top_iff A p.1 p.2).1 hs k)
  rw [this]
  refine (MeasurableSet.iUnion fun n => measurableSet_stop_eq A n e).union ?_
  refine (measurable_stopTime A (measurableSet_singleton ⊤)).inter ?_
  by_cases h : A.dflt = e
  · simp [h]
  · simp [h]

theorem stop_congr (A : DiscProcedure E Z Ω) {n : ℕ} {ω ω' : ℕ → Z} (w : Ω)
    (h : ∀ t < n, ω t = ω' t) (e : E) :
    ((∀ k < n, A.dec k ω w = none) ∧ A.dec n ω w = some e)
      ↔ ((∀ k < n, A.dec k ω' w = none) ∧ A.dec n ω' w = some e) := by
  have hk : ∀ k ≤ n, A.dec k ω w = A.dec k ω' w := fun k hk =>
    A.adapted k ω ω' w fun t ht => h t (lt_of_lt_of_le ht hk)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hkn => (hk k hkn.le).symm.trans (h1 k hkn), (hk n le_rfl).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hkn => (hk k hkn.le).trans (h1 k hkn), (hk n le_rfl).trans h2⟩

/-- `E_m` depends only on the first `m` queries and on `w`. -/
theorem discEm_congr (A : DiscProcedure Ens2 Obs2 Ω) {m : ℕ} {ω ω' : ℕ → Obs2} (w : Ω)
    (h : ∀ t < m, ω t = ω' t) : discEm A m (ω, w) ↔ discEm A m (ω', w) := by
  rw [discEm_iff, discEm_iff]
  constructor
  · rintro ⟨n, hnm, hn⟩
    exact ⟨n, hnm, (stop_congr A w (fun t ht => h t (ht.trans hnm)) _).1 hn⟩
  · rintro ⟨n, hnm, hn⟩
    exact ⟨n, hnm, (stop_congr A w (fun t ht => h t (ht.trans hnm)) _).2 hn⟩

/-- The extension of the first `n` queries by the default query. -/
def extW (n : ℕ) (x : Fin n → Obs2) : ℕ → Obs2 := fun t => if h : t < n then x ⟨t, h⟩ else default

theorem measurable_extW (n : ℕ) : Measurable (extW n) := by
  refine measurable_pi_lambda _ fun t => ?_
  by_cases h : t < n
  · simp only [extW, h, dif_pos]
    exact measurable_pi_apply _
  · simp only [extW, h, dif_neg, not_false_eq_true]
    exact measurable_const

theorem extW_restrict (n : ℕ) (ω : ℕ → Obs2) :
    ∀ t < n, extW n (fun k : Fin n => ω k) t = ω t := by
  intro t ht
  simp [extW, ht]

theorem isFm_stop (A : DiscProcedure Ens2 Obs2 Ω) (n : ℕ) (e : Ens2) :
    IsFm n {p : (ℕ → Obs2) × Ω | (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some e} := by
  refine ⟨(fun xw : (Fin n → Obs2) × Ω => (extW n xw.1, xw.2)) ⁻¹'
      {p : (ℕ → Obs2) × Ω | (∀ k < n, A.dec k p.1 p.2 = none) ∧ A.dec n p.1 p.2 = some e}, ?_, ?_⟩
  · exact ((measurable_extW n).comp measurable_fst).prodMk measurable_snd
      (measurableSet_stop_eq A n e)
  · ext p
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    exact (stop_congr A p.2 (fun t ht => (extW_restrict n p.1 t ht).symm) e)

/-- The event that the procedure deploys `e` lies in `𝓕_M`. -/
theorem isFN_deploysCand (A : DiscProcedure Ens2 Obs2 Ω) :
    IsFN A.stopTime {p | deploysCand A p} := by
  refine ⟨measurableSet_deploysCand A, fun n => ?_⟩
  have : {p | deploysCand A p} ∩ {p | A.stopTime p.1 p.2 = n}
      = {p : (ℕ → Obs2) × Ω | (∀ k < n, A.dec k p.1 p.2 = none)
          ∧ A.dec n p.1 p.2 = some Ens2.cand} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [← stopTime_eq_and_ehat_iff]
    unfold deploysCand
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h1⟩
      rw [h1]
      exact ENat.coe_lt_top n
  rw [this]
  exact isFm_stop A n Ens2.cand

/-! ### Auxiliary results: the regret on the two-point instance -/

theorem regDisc_eq (A : DiscProcedure Ens2 Obs2 Ω) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (q cmax : ℝ) (p : (ℕ → Obs2) × Ω) (hp : ∀ t, p.1 t = pt1 cmax ∨ p.1 t = pt2 cmax) :
    regDisc A γ q cmax p = regFun γ cmax (A.stopTime p.1 p.2) (A.ehat p.1 p.2) := by
  have hcall : ∀ t, call (p.1 t) = cmax := fun t => by
    rcases hp t with h | h <;> rw [h] <;> simp [call, pt1, pt2]
  unfold regDisc DiscPopulation.Jgam
  rw [cμ_hardLaw, cμ_hardLaw]
  have : (fun t : ℕ => if (t : ℕ∞) < A.stopTime p.1 p.2
        then γ ^ t * (pop2 (hardLaw q cmax)).gcall (p.1 t) else 0)
      = fun t : ℕ => if (t : ℕ∞) < A.stopTime p.1 p.2 then γ ^ t * cmax else 0 := by
    funext t
    show (if (t : ℕ∞) < A.stopTime p.1 p.2 then γ ^ t * call (p.1 t) else 0) = _
    rw [hcall]
  rw [this, tsum_lt_stop hγ0 hγ1, if_pos rfl]
  unfold regFun
  split_ifs <;> ring

theorem measurable_regFun (A : DiscProcedure Ens2 Obs2 Ω) (γ cmax : ℝ) :
    Measurable (fun p : (ℕ → Obs2) × Ω => regFun γ cmax (A.stopTime p.1 p.2) (A.ehat p.1 p.2)) := by
  have : (fun p : (ℕ → Obs2) × Ω => regFun γ cmax (A.stopTime p.1 p.2) (A.ehat p.1 p.2))
      = fun p => if A.ehat p.1 p.2 = Ens2.cand then regFun γ cmax (A.stopTime p.1 p.2) Ens2.cand
          else regFun γ cmax (A.stopTime p.1 p.2) Ens2.triv := by
    funext p
    split_ifs with h
    · rw [h]
    · cases he : A.ehat p.1 p.2
      · rfl
      · exact absurd he h
  rw [this]
  exact Measurable.ite (measurableSet_ehat_eq A Ens2.cand)
    ((measurable_of_countable (fun M => regFun γ cmax M Ens2.cand)).comp (measurable_stopTime A))
    ((measurable_of_countable (fun M => regFun γ cmax M Ens2.triv)).comp (measurable_stopTime A))

instance isProbabilityMeasure_stream (P : DiscPopulation E Z) [IsProbabilityMeasure P.law] :
    IsProbabilityMeasure P.stream := by
  unfold DiscPopulation.stream
  infer_instance

theorem measureReal_mono_ae' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

theorem hardLaw_cost (q : ℝ) {cmax : ℝ} (hc : 0 < cmax) :
    ∃ C : ℝ, ∀ᵐ o ∂(hardLaw q cmax), 0 ≤ o.c0 ∧ 0 ≤ o.c1 ∧ call o ≤ C := by
  refine ⟨cmax, ?_⟩
  filter_upwards [hardLaw_ae q cmax] with o ho
  rcases ho with rfl | rfl <;> simp [pt1, pt2, call, hc.le]

end DiscAux

/-- **Lemma B.4(1).** For `0 < Δ ≤ min{α, 1-α}/4`: the costs are nonnegative and every query has the
full-observation cost `c_max` almost surely; on `I_+`, `e` meets the target with margin `2Δ`, costs
nothing and is the unique cheapest feasible ensemble, and the trivial ensemble costs `Δ c_max` more
per query; on `I_-`, `e` is infeasible and the trivial ensemble is feasible. -/
theorem lemmaB4_1 {α Δ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) :
    let Pp := pop2 (hardLaw (α + 2 * Δ) cmax)
    let Pm := pop2 (hardLaw (α - 2 * Δ) cmax)
    (∀ᵐ o ∂Pp.law, 0 ≤ o.c0 ∧ 0 ≤ o.c1 ∧ call o = cmax) ∧
    (∀ᵐ o ∂Pm.law, 0 ≤ o.c0 ∧ 0 ≤ o.c1 ∧ call o = cmax) ∧
    Pp.aμ Ens2.cand = α + 2 * Δ ∧ Pp.cμ Ens2.cand = 0 ∧ Pp.cμ Ens2.triv = cmax ∧
    (∀ e, α ≤ Pp.aμ e → e ≠ Ens2.cand → Pp.cμ Ens2.cand < Pp.cμ e) ∧
    Pp.cμ Ens2.cand + Δ * cmax ≤ Pp.cμ Ens2.triv ∧
    Pm.aμ Ens2.cand = α - 2 * Δ ∧ Pm.aμ Ens2.cand < α ∧ α ≤ Pm.aμ Ens2.triv := by
  dsimp only
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hqp0 : 0 ≤ α + 2 * Δ := by linarith
  have hqp1 : α + 2 * Δ ≤ 1 := by linarith
  have hqm0 : 0 ≤ α - 2 * Δ := by linarith
  have hqm1 : α - 2 * Δ ≤ 1 := by linarith
  have hcost : ∀ q, ∀ᵐ o ∂(pop2 (hardLaw q cmax)).law, 0 ≤ o.c0 ∧ 0 ≤ o.c1 ∧ call o = cmax := by
    intro q
    filter_upwards [DiscAux.hardLaw_ae q cmax] with o ho
    rcases ho with rfl | rfl <;> simp [DiscAux.pt1, DiscAux.pt2, call, hc.le]
  refine ⟨hcost _, hcost _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DiscAux.aμ_hardLaw_cand, DiscAux.clip01_of_mem hqp0 hqp1]
  · rw [DiscAux.cμ_hardLaw, if_pos rfl]
  · rw [DiscAux.cμ_hardLaw, if_neg (by simp)]
  · intro e _ he
    cases e with
    | triv =>
      rw [DiscAux.cμ_hardLaw, DiscAux.cμ_hardLaw, if_pos rfl, if_neg (by simp)]
      exact hc
    | cand => exact absurd rfl he
  · rw [DiscAux.cμ_hardLaw, DiscAux.cμ_hardLaw, if_pos rfl, if_neg (by simp)]
    have : Δ ≤ 1 := by linarith
    nlinarith
  · rw [DiscAux.aμ_hardLaw_cand, DiscAux.clip01_of_mem hqm0 hqm1]
  · rw [DiscAux.aμ_hardLaw_cand, DiscAux.clip01_of_mem hqm0 hqm1]
    linarith
  · rw [DiscAux.aμ_hardLaw_triv]
    linarith

/-- **Lemma B.4(2).** A uniformly `δ`-safe procedure deploys `e` on `I_-` with probability at
most `δ`, irrespective of `M`. -/
theorem lemmaB4_2 {α Δ δ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hsafe : DiscUniformlySafe A ν α δ) :
    ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real {p | deploysCand A p} ≤ δ := by
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hqm0 : 0 ≤ α - 2 * Δ := by linarith
  have hqm1 : α - 2 * Δ ≤ 1 := by linarith
  have hs := hsafe (hardLaw (α - 2 * Δ) cmax) (DiscAux.hardLaw_cost (α - 2 * Δ) hc)
  have hsub : {p | A.stopTime p.1 p.2 = ⊤
      ∨ α ≤ (pop2 (hardLaw (α - 2 * Δ) cmax)).aμ (A.ehat p.1 p.2)} ⊆ {p | deploysCand A p}ᶜ := by
    intro p hp hd
    rcases hp with h | h
    · exact absurd h (ne_of_lt hd.1)
    · rw [hd.2, DiscAux.aμ_hardLaw_cand, DiscAux.clip01_of_mem hqm0 hqm1] at h
      linarith
  have h2 := measureReal_mono hsub (μ := (pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν)
  rw [probReal_compl_eq_one_sub (DiscAux.measurableSet_deploysCand A)] at h2
  linarith

/-- **Proposition B.2(c).** For `δ < 1/16`, a uniformly `(α, δ)`-realized-safe procedure deploys
`e` on `I_-` with probability at most `δ/(1 - exp(-8Δ² N_γ)) ≤ 2δ` whenever `8Δ² N_γ ≥ log 2`. -/
theorem propB2_c {α Δ δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 16) (hN : Real.log 2 ≤ 8 * Δ ^ 2 * Ngam γ)
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : DiscRealizedSafe A ν γ α δ) :
    ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real {p | deploysCand A p}
        ≤ δ / (1 - Real.exp (-(8 * Δ ^ 2 * Ngam γ))) ∧
      δ / (1 - Real.exp (-(8 * Δ ^ 2 * Ngam γ))) ≤ 2 * δ := by
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hqm0 : 0 ≤ α - 2 * Δ := by linarith
  have hqm1 : α - 2 * Δ ≤ 1 := by linarith
  have hN0 : 0 < Ngam γ := by unfold Ngam; exact div_pos (by linarith) (by linarith)
  have hx0 : 0 < 8 * Δ ^ 2 * Ngam γ := by positivity
  have hδ'0 : 0 < Real.exp (-(8 * Δ ^ 2 * Ngam γ)) := Real.exp_pos _
  have hδ'1 : Real.exp (-(8 * Δ ^ 2 * Ngam γ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hhalf : Real.exp (-(8 * Δ ^ 2 * Ngam γ)) ≤ 1 / 2 := by
    calc Real.exp (-(8 * Δ ^ 2 * Ngam γ)) ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · have hρ : rhoGam γ (Real.exp (-(8 * Δ ^ 2 * Ngam γ))) = 2 * Δ := by
      unfold rhoGam
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have : 8 * Δ ^ 2 * Ngam γ / (2 * Ngam γ) = (2 * Δ) ^ 2 := by
        field_simp
        ring
      rw [this, Real.sqrt_sq (by linarith)]
    have hs := hsafe (hardLaw (α - 2 * Δ) cmax) (DiscAux.hardLaw_cost (α - 2 * Δ) hc)
    have hb := ((pop2 (hardLaw (α - 2 * Δ) cmax)).propB2_b ν DiscAux.measurable_agree
      DiscAux.agree_bin A (α := α) hγ0 hγ1 hδ'0 hδ'1 (DiscAux.isFN_deploysCand A)
      (fun p hp => hp.1)).2
    have hsub : {p | deploysCand A p} ⊆ {p | (pop2 (hardLaw (α - 2 * Δ) cmax)).aμ (A.ehat p.1 p.2)
        ≤ α - rhoGam γ (Real.exp (-(8 * Δ ^ 2 * Ngam γ)))} := by
      intro p hp
      simp only [Set.mem_setOf_eq]
      rw [hp.2, DiscAux.aμ_hardLaw_cand, DiscAux.clip01_of_mem hqm0 hqm1, hρ]
    have h1 := hb hsub
    have hsub2 : {p | A.stopTime p.1 p.2 = ⊤
        ∨ α ≤ (pop2 (hardLaw (α - 2 * Δ) cmax)).Agam γ A p.1 p.2}
        ⊆ {p | deploysCand A p}ᶜ ∪ ({p | deploysCand A p}
          ∩ {p | α ≤ (pop2 (hardLaw (α - 2 * Δ) cmax)).Agam γ A p.1 p.2}) := by
      intro p hp
      by_cases hpS : deploysCand A p
      · right
        refine ⟨hpS, ?_⟩
        rcases hp with h | h
        · exact absurd h (ne_of_lt hpS.1)
        · exact h
      · left
        exact hpS
    have h2 := (measureReal_mono hsub2
      (μ := (pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν)).trans (measureReal_union_le _ _)
    rw [probReal_compl_eq_one_sub (DiscAux.measurableSet_deploysCand A)] at h2
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- **Lemma B.4(3).** On `I_+`, `Reg_γ ≥ c_max (1 - γ^m) H ≥ c_max m/2` outside `E_m`, for
`m ≤ H`. -/
theorem lemmaB4_3 {α Δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) (hγ0 : 0 < γ) (hγ1 : γ < 1) {m : ℕ}
    (hmH : (m : ℝ) ≤ 1 / (1 - γ)) (A : DiscProcedure Ens2 Obs2 Ω) (p : (ℕ → Obs2) × Ω)
    (hp : ∀ t, p.1 t = ⟨some false, some false, cmax, 0⟩ ∨ p.1 t = ⟨some false, some true, cmax, 0⟩)
    (hE : ¬ discEm A m p) :
    cmax * ((1 - γ ^ m) * (1 / (1 - γ))) ≤ regDisc A γ (α + 2 * Δ) cmax p ∧
      cmax * (m / 2) ≤ cmax * ((1 - γ ^ m) * (1 / (1 - γ))) := by
  have hp' : ∀ t, p.1 t = DiscAux.pt1 cmax ∨ p.1 t = DiscAux.pt2 cmax := hp
  rw [DiscAux.regDisc_eq A hγ0 hγ1 _ cmax p hp']
  refine ⟨DiscAux.regFun_ge hγ0 hγ1 hc.le m _ _ hE, ?_⟩
  exact mul_le_mul_of_nonneg_left (half_le_one_sub_pow_mul_H hγ0 hγ1 hmH) hc.le

/-- The queries of the two-point instances take the two values of `hardLaw` almost surely. -/
theorem hardLaw_support {q cmax : ℝ} :
    ∀ᵐ ω ∂(pop2 (hardLaw q cmax)).stream,
      ∀ t, ω t = ⟨some false, some false, cmax, 0⟩ ∨ ω t = ⟨some false, some true, cmax, 0⟩ := by
  rw [ae_all_iff]
  intro t
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => hardLaw q cmax) t
    ).quasiMeasurePreserving.ae (DiscAux.hardLaw_ae q cmax)

/-- **Lemma B.4(4)**, law: the first `m` agreement indicators of `e` are i.i.d. Bernoulli. -/
theorem lemmaB4_law {q cmax : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (m : ℕ) (z : Fin m → Bool) :
    (pop2 (hardLaw q cmax)).stream.real
      {ω | ∀ k : Fin m, agree Ens2.cand (ω k) = if z k then 1 else 0} = bernLaw m q z := by
  set zext : ℕ → Bool := fun t => if h : t < m then z ⟨t, h⟩ else false with hzext
  set tset : ℕ → Set Obs2 := fun t => {o | agree Ens2.cand o = if zext t then 1 else 0} with htset
  have hset : {ω : ℕ → Obs2 | ∀ k : Fin m, agree Ens2.cand (ω k) = if z k then 1 else 0}
      = Set.pi (↑(Finset.range m)) tset := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, htset, hzext]
    constructor
    · intro h t ht
      rw [dif_pos ht]
      exact h ⟨t, ht⟩
    · intro h k
      have := h k k.2
      rw [dif_pos k.2] at this
      exact this
  have hmeas : ∀ i ∈ Finset.range m, MeasurableSet (tset i) := fun i _ =>
    DiscAux.measurable_agree _ (measurableSet_singleton _)
  rw [measureReal_def, hset]
  unfold DiscPopulation.stream
  rw [Measure.infinitePi_pi _ hmeas, ENNReal.toReal_prod,
    Finset.prod_range (fun i => ((pop2 (hardLaw q cmax)).law (tset i)).toReal)]
  unfold bernLaw
  apply Finset.prod_congr rfl
  intro k _
  have hk : zext k = z k := by simp [hzext, k.2]
  show (hardLaw q cmax {o | agree Ens2.cand o = if zext k then 1 else 0}).toReal = _
  rw [hk, DiscAux.hardLaw_agree, DiscAux.clip01_of_mem hq.1 hq.2]

namespace DiscAux

/-! ### Auxiliary results: integrability of the regret and the test of Lemma B.4(5) -/

theorem stream_prod_support (q cmax : ℝ) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂((pop2 (hardLaw q cmax)).stream.prod ν), ∀ t, p.1 t = pt1 cmax ∨ p.1 t = pt2 cmax :=
  Measure.quasiMeasurePreserving_fst.ae hardLaw_support

theorem regDisc_ae_eq (A : DiscProcedure Ens2 Obs2 Ω) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (q cmax : ℝ) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    regDisc A γ q cmax =ᵐ[(pop2 (hardLaw q cmax)).stream.prod ν]
      fun p => regFun γ cmax (A.stopTime p.1 p.2) (A.ehat p.1 p.2) := by
  filter_upwards [stream_prod_support q cmax ν] with p hp
  exact regDisc_eq A hγ0 hγ1 q cmax p hp

theorem integrable_regDisc (A : DiscProcedure Ens2 Obs2 Ω) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (q : ℝ) {cmax : ℝ} (hc : 0 ≤ cmax) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    Integrable (regDisc A γ q cmax) ((pop2 (hardLaw q cmax)).stream.prod ν) := by
  refine Integrable.congr ?_ (regDisc_ae_eq A hγ0 hγ1 q cmax ν).symm
  refine Integrable.of_bound (measurable_regFun A γ cmax).aestronglyMeasurable
    (cmax * (1 / (1 - γ))) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (regFun_nonneg hγ0 hγ1 hc _ _)]
  exact regFun_le hγ0 hγ1 hc _ _

theorem regDisc_nonneg_ae (A : DiscProcedure Ens2 Obs2 Ω) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (q : ℝ) {cmax : ℝ} (hc : 0 ≤ cmax) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    0 ≤ᵐ[(pop2 (hardLaw q cmax)).stream.prod ν] regDisc A γ q cmax := by
  filter_upwards [regDisc_ae_eq A hγ0 hγ1 q cmax ν] with p hp
  rw [hp]
  exact regFun_nonneg hγ0 hγ1 hc _ _

/-- The queries encoded by a word of agreement indicators. -/
def wordSeq (cmax : ℝ) {m : ℕ} (z : Fin m → Bool) : ℕ → Obs2 :=
  fun t => if h : t < m then (if z ⟨t, h⟩ then pt1 cmax else pt2 cmax) else pt1 cmax

/-- The event that the first `m` agreement indicators of `e` form the word `z`. -/
def cyl (m : ℕ) (z : Fin m → Bool) : Set (ℕ → Obs2) :=
  {ω | ∀ k : Fin m, agree Ens2.cand (ω k) = if z k then 1 else 0}

theorem measurableSet_cyl (m : ℕ) (z : Fin m → Bool) : MeasurableSet (cyl m z) := by
  have : cyl m z = ⋂ k : Fin m, (fun ω : ℕ → Obs2 => agree Ens2.cand (ω k)) ⁻¹'
      {if z k then (1 : ℝ) else 0} := by
    ext ω
    simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun k =>
    ((measurable_agree _).comp (measurable_pi_apply _)) (measurableSet_singleton _)

theorem cyl_disjoint (m : ℕ) : Pairwise (Function.onFun Disjoint (cyl m)) := by
  intro z z' hzz'
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  apply hzz'
  funext k
  have := (h1 k).symm.trans (h2 k)
  cases hz : z k <;> cases hz' : z' k <;> simp_all

theorem eq_wordSeq_of_mem_cyl {cmax : ℝ} {m : ℕ} {z : Fin m → Bool} {ω : ℕ → Obs2}
    (hp : ∀ t, ω t = pt1 cmax ∨ ω t = pt2 cmax) (hω : ω ∈ cyl m z) :
    ∀ t < m, ω t = wordSeq cmax z t := by
  intro t ht
  have h := hω ⟨t, ht⟩
  simp only [wordSeq, dif_pos ht]
  rcases hp t with h' | h'
  · rw [h'] at h ⊢
    cases hz : z ⟨t, ht⟩
    · rw [hz] at h; simp [agree, pt1] at h
    · rfl
  · rw [h'] at h ⊢
    cases hz : z ⟨t, ht⟩
    · rfl
    · rw [hz] at h; simp [agree, pt2] at h

theorem mem_cyl_self (m : ℕ) (ω : ℕ → Obs2) :
    ω ∈ cyl m (fun k => decide (agree Ens2.cand (ω k) = 1)) := by
  intro k
  rcases agree_bin Ens2.cand (ω k) with h | h <;> simp [h]

/-- The probability of `E_m` is the expectation of the test `z ↦ ν{w | E_m(o_z, w)}` of the
first `m` agreement indicators. -/
theorem prob_discEm (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (m : ℕ) {q cmax : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    ((pop2 (hardLaw q cmax)).stream.prod ν).real {p | discEm A m p}
      = ∑ z : Fin m → Bool, bernLaw m q z * ν.real {w | discEm A m (wordSeq cmax z, w)} := by
  set μ := (pop2 (hardLaw q cmax)).stream.prod ν with hμ
  have hae : {p | discEm A m p} =ᵐ[μ]
      ⋃ z : Fin m → Bool, cyl m z ×ˢ {w | discEm A m (wordSeq cmax z, w)} := by
    rw [Filter.eventuallyEq_set]
    filter_upwards [stream_prod_support q cmax ν] with p hp
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => decide (agree Ens2.cand (p.1 k) = 1), mem_cyl_self m p.1, ?_⟩
      exact (discEm_congr A p.2 (eq_wordSeq_of_mem_cyl hp (mem_cyl_self m p.1))).1 h
    · rintro ⟨z, hz, hw⟩
      exact (discEm_congr A p.2 (eq_wordSeq_of_mem_cyl hp hz)).2 hw
  rw [measureReal_congr hae, measureReal_iUnion_fintype]
  · apply Finset.sum_congr rfl
    intro z _
    rw [measureReal_prod_prod]
    congr 1
    exact lemmaB4_law hq m z
  · intro z z' hzz'
    exact Set.disjoint_prod.2 (Or.inl (cyl_disjoint m hzz'))
  · intro z
    exact (measurableSet_cyl m z).prod (measurable_prodMk_left (measurableSet_discEm A m))

end DiscAux

/-- **Lemma B.4(4).** `KL(Pr_+^{(m)} ‖ Pr_-^{(m)}) = m kl(q_+, q_-) ≤ Λ'_α m Δ²`. -/
theorem lemmaB4_4 {α Δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ min α (1 - α) / 4) (m : ℕ) :
    KLf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) = m * klB (α + 2 * Δ) (α - 2 * Δ) ∧
      KLf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) ≤ LambdaAlpha' α * m * Δ ^ 2 := by
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hqp : 0 ≤ α + 2 * Δ ∧ α + 2 * Δ ≤ 1 := ⟨by linarith, by linarith⟩
  have hqm : 0 < α - 2 * Δ ∧ α - 2 * Δ < 1 := ⟨by linarith, by linarith⟩
  have hKL := bernLaw_KL (m := m) hqp hqm
  refine ⟨hKL, ?_⟩
  rw [hKL]
  have hkl := klB_le_chi2 hqp.1 hqp.2 hqm.1 hqm.2
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hD : 0 < (α - 2 * Δ) * (1 - (α - 2 * Δ)) := mul_pos hqm.1 (by linarith)
  have hden : α / 2 * (1 - α) ≤ (α - 2 * Δ) * (1 - (α - 2 * Δ)) := by
    have h1 : α / 2 ≤ α - 2 * Δ := by linarith
    have h2 : 1 - α ≤ 1 - (α - 2 * Δ) := by linarith
    exact mul_le_mul h1 h2 (by linarith) (by linarith)
  have hb : (α + 2 * Δ - (α - 2 * Δ)) ^ 2 / ((α - 2 * Δ) * (1 - (α - 2 * Δ)))
      ≤ LambdaAlpha' α * Δ ^ 2 := by
    rw [div_le_iff₀ hD]
    have h64 : 32 ≤ 64 / (α * (1 - α)) * ((α - 2 * Δ) * (1 - (α - 2 * Δ))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hαα]
      nlinarith
    unfold LambdaAlpha'
    nlinarith [sq_nonneg Δ]
  calc (m : ℝ) * klB (α + 2 * Δ) (α - 2 * Δ) ≤ m * (LambdaAlpha' α * Δ ^ 2) :=
        mul_le_mul_of_nonneg_left (hkl.trans hb) (Nat.cast_nonneg m)
    _ = LambdaAlpha' α * m * Δ ^ 2 := by ring

/-- **Lemma B.4(5).** The probability of `E_m` under `I_±` is the expectation of one randomized test
of the first `m` agreement indicators, so that `Pr_+(E_m) ≤ Pr_-(E_m) + TV` and
`KL ≥ kl(Pr_+(E_m), Pr_-(E_m))`. -/
theorem lemmaB4_5 {α Δ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ min α (1 - α) / 4) (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (m : ℕ) :
    let pp := ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p}
    let pm := ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p}
    (∃ φ : (Fin m → Bool) → ℝ, (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      pp = ∑ z, bernLaw m (α + 2 * Δ) z * φ z ∧ pm = ∑ z, bernLaw m (α - 2 * Δ) z * φ z) ∧
    pp ≤ pm + TVf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) ∧
    klB pp pm ≤ KLf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) := by
  intro pp pm
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hqp : 0 ≤ α + 2 * Δ ∧ α + 2 * Δ ≤ 1 := ⟨by linarith, by linarith⟩
  have hqm : 0 < α - 2 * Δ ∧ α - 2 * Δ < 1 := ⟨by linarith, by linarith⟩
  set φ : (Fin m → Bool) → ℝ := fun z => ν.real {w | discEm A m (DiscAux.wordSeq cmax z, w)}
    with hφ_def
  have hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 := fun z => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hpp : pp = ∑ z, bernLaw m (α + 2 * Δ) z * φ z := DiscAux.prob_discEm A ν m hqp
  have hpm : pm = ∑ z, bernLaw m (α - 2 * Δ) z * φ z :=
    DiscAux.prob_discEm A ν m ⟨hqm.1.le, hqm.2.le⟩
  refine ⟨⟨φ, hφ, hpp, hpm⟩, ?_, ?_⟩
  · rw [hpp, hpm]
    exact test_le_add_TVf _ _ φ hφ
  · rw [hpp, hpm]
    obtain ⟨h1, h2⟩ := bernLaw_prob (m := m) hqp
    obtain ⟨_, h4⟩ := bernLaw_prob (m := m) ⟨hqm.1.le, hqm.2.le⟩
    exact klB_le_KLf _ _ φ h1 h2 (bernLaw_pos hqm) h4 hφ

/-- **Proposition B.1, Theorem 4**, under the hypothesis that the procedure deploys `e` on `I_-`
with probability at most `δ`: for `0 < Δ ≤ min{α, 1-α}/4` with `m = ⌊log(1/δ)/(8 Λ'_α Δ²)⌋ ≥ 1`
and `H ≥ m`, the expected regret on `I_+` is at least `c_max α(1-α) log(1/δ)/(8192 Δ²)`. -/
theorem theorem4H_core {α δ Δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 8) (hΔ0 : 0 < Δ) (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (hm : 1 ≤ ⌊Real.log (1 / δ) / (8 * LambdaAlpha' α * Δ ^ 2)⌋₊)
    (hH : (⌊Real.log (1 / δ) / (8 * LambdaAlpha' α * Δ ^ 2)⌋₊ : ℝ) ≤ 1 / (1 - γ))
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hneg : ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real {p | deploysCand A p} ≤ δ) :
    cmax * (α * (1 - α) * Real.log (1 / δ) / (8192 * Δ ^ 2))
      ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
  set x := Real.log (1 / δ) / (8 * LambdaAlpha' α * Δ ^ 2) with hx
  set m := ⌊x⌋₊ with hm_def
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hqm : 0 < α - 2 * Δ ∧ α - 2 * Δ < 1 := ⟨by linarith, by linarith⟩
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hΛ : 0 < LambdaAlpha' α := div_pos (by norm_num) hαα
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hx0 : 0 ≤ x := by positivity
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hH0 : 0 < 1 / (1 - γ) := div_pos one_pos (by linarith)
  have hγm : γ ^ m < 1 := pow_lt_one₀ hγ0.le hγ1 (Nat.one_le_iff_ne_zero.mp hm)
  set c := cmax * ((1 - γ ^ m) * (1 / (1 - γ))) with hc_def
  have hcpos : 0 < c := mul_pos hc (mul_pos (by linarith) hH0)
  have hRint := DiscAux.integrable_regDisc A hγ0 hγ1 (α + 2 * Δ) hc.le ν
  have hR0 := DiscAux.regDisc_nonneg_ae A hγ0 hγ1 (α + 2 * Δ) hc.le ν
  have hRlow : ∀ᵐ p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν),
      p ∈ {p | discEm A m p}ᶜ → p ∈ {p | c ≤ regDisc A γ (α + 2 * Δ) cmax p} := by
    filter_upwards [DiscAux.stream_prod_support (α + 2 * Δ) cmax ν] with p hp hE
    exact (lemmaB4_3 hα0 hα1 hΔ0 hΔ hc hγ0 hγ1 hH A p hp hE).1
  have key : c / 4 ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p
      ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
    by_contra hlt
    rw [not_le] at hlt
    have hmk := mul_meas_ge_le_integral_of_nonneg hR0 hRint c
    have h1 : ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real
        {p | c ≤ regDisc A γ (α + 2 * Δ) cmax p} < 1 / 4 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    have h2 := DiscAux.measureReal_mono_ae' hRlow
    rw [probReal_compl_eq_one_sub (DiscAux.measurableSet_discEm A m)] at h2
    have hpm : ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p} ≤ δ :=
      (measureReal_mono fun p hp => DiscAux.discEm_deploysCand A m p hp).trans hneg
    obtain ⟨⟨φ, hφ, hppφ, hpmφ⟩, -, hkl⟩ := lemmaB4_5 (cmax := cmax) hα0 hα1 hΔ0 hΔ A ν m
    have hKL := (lemmaB4_4 hα0 hα1 hΔ0 hΔ m).2
    have hmb : LambdaAlpha' α * m * Δ ^ 2 ≤ Real.log (1 / δ) / 8 := by
      have hΛne : LambdaAlpha' α ≠ 0 := hΛ.ne'
      have hΔne : Δ ≠ 0 := hΔ0.ne'
      have : LambdaAlpha' α * x * Δ ^ 2 = Real.log (1 / δ) / 8 := by
        rw [hx]
        field_simp
      calc LambdaAlpha' α * m * Δ ^ 2 ≤ LambdaAlpha' α * x * Δ ^ 2 := by gcongr
        _ = _ := this
    have hpm0 : 0 < ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real
        {p | discEm A m p} := by
      rcases (measureReal_nonneg (μ := (pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν)
        (s := {p | discEm A m p})).lt_or_eq with h | h
      · exact h
      · exfalso
        rw [hpmφ] at h
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z _ => mul_nonneg (bernLaw_pos hqm z).le (hφ z).1)).1 h.symm
        have hφ0 : ∀ z, φ z = 0 := fun z => by
          rcases mul_eq_zero.1 (hall z (Finset.mem_univ z)) with h' | h'
          · exact absurd h' (bernLaw_pos hqm z).ne'
          · exact h'
        have : ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p} = 0 := by
          rw [hppφ]
          simp [hφ0]
        linarith
    have hge := klB_ge (measureReal_nonneg (μ := (pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν)
      (s := {p | discEm A m p})) measureReal_le_one hpm0 (by linarith)
    have hlog : Real.log (1 / δ) ≤ Real.log (1 / ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod
        ν).real {p | discEm A m p}) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hpm0 hpm)
    have hlog2 : 2 * Real.log 2 ≤ Real.log (1 / δ) := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h4]
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
    have h34 : 3 / 4 * Real.log (1 / δ)
        ≤ ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p}
          * Real.log (1 / ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real
            {p | discEm A m p}) :=
      mul_le_mul (by linarith) hlog hL.le measureReal_nonneg
    linarith
  have hhalf := half_le_one_sub_pow_mul_H hγ0 hγ1 hH
  have hx2 : x ≤ 2 * m := by linarith
  have hαne : α ≠ 0 := hα0.ne'
  have hα1ne : 1 - α ≠ 0 := by linarith
  have hΔne : Δ ≠ 0 := hΔ0.ne'
  have htarget : α * (1 - α) * Real.log (1 / δ) / (8192 * Δ ^ 2) = x / 16 := by
    rw [hx]
    unfold LambdaAlpha'
    field_simp
    ring
  rw [htarget]
  have hcm : cmax * ((m : ℝ) / 2) ≤ c := mul_le_mul_of_nonneg_left hhalf hc.le
  have hcx : cmax * x ≤ cmax * (2 * m) := mul_le_mul_of_nonneg_left hx2 hc.le
  linarith

/-- The constant `ψ'_{α,δ}` of the worst-case lower bound on the discounted stream. -/
noncomputable def psiH (α δ : ℝ) : ℝ :=
  min (min α (1 - α) / 4) ((2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α) ^ ((1 : ℝ) / 3))

namespace DiscAux

theorem psiH_pos {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : δ < 1 / 4) : 0 < psiH α δ := by
  unfold psiH
  apply lt_min
  · have : 0 < min α (1 - α) := lt_min hα0 (by linarith)
    linarith
  · apply Real.rpow_pos_of_pos
    apply div_pos
    · have : 0 < 1 / 4 - δ := by linarith
      positivity
    · unfold LambdaAlpha'
      exact div_pos (by norm_num) (mul_pos hα0 (by linarith))

/-- `Δ = ψ' H^{-1/3}` is admissible. -/
theorem psiH_Δ {α δ γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ : δ < 1 / 4) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    0 < psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3) ∧
      psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3) ≤ min α (1 - α) / 4 := by
  have hH1 : 1 ≤ 1 / (1 - γ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hψ := psiH_pos hα0 hα1 hδ
  refine ⟨mul_pos hψ (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
  have h1 : (1 / (1 - γ)) ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
  calc psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3) ≤ psiH α δ * 1 :=
        mul_le_mul_of_nonneg_left h1 hψ.le
    _ = psiH α δ := mul_one _
    _ ≤ min α (1 - α) / 4 := min_le_left _ _

end DiscAux

/-- **Proposition B.1, Theorem 5**, under the same hypothesis: for `H ≥ (2/ψ')^{3/2}` and
`Δ = ψ' H^{-1/3}`, the regret on `I_+` is at least `¼ c_max ψ' H^{2/3}` with probability at least
`3/4`, and the expected regret is at least `3/16 c_max ψ' H^{2/3}`. -/
theorem theorem5H_core {α δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 8) (hc : 0 < cmax) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hH : (2 / psiH α δ) ^ ((3 : ℝ) / 2) ≤ 1 / (1 - γ))
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hneg : ((pop2 (hardLaw (α - 2 * (psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3))) cmax)).stream.prod
      ν).real {p | deploysCand A p} ≤ δ) :
    let Δ := psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3)
    3 / 4 ≤ ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real
        {p | cmax * psiH α δ * (1 / (1 - γ)) ^ ((2 : ℝ) / 3) / 4 ≤ regDisc A γ (α + 2 * Δ) cmax p} ∧
      3 / 16 * cmax * psiH α δ * (1 / (1 - γ)) ^ ((2 : ℝ) / 3)
        ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
  intro Δ
  have hΔdef : Δ = psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3) := rfl
  clear_value Δ
  obtain ⟨hΔ0, hΔle⟩ := DiscAux.psiH_Δ hα0 hα1 (by linarith : δ < 1 / 4) hγ0 hγ1
  rw [← hΔdef] at hΔ0 hΔle hneg
  have hψ0 : 0 < psiH α δ := DiscAux.psiH_pos hα0 hα1 (by linarith)
  set ψ := psiH α δ with hψ_def
  set H := 1 / (1 - γ) with hH_def
  have hH1 : 1 ≤ H := by rw [hH_def, le_div_iff₀ (by linarith)]; linarith
  have hH0 : 0 < H := by linarith
  have hmin1 : min α (1 - α) ≤ α := min_le_left _ _
  have hmin2 : min α (1 - α) ≤ 1 - α := min_le_right _ _
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hΛ : 0 < LambdaAlpha' α := div_pos (by norm_num) hαα
  have hψ3 : ψ ^ 3 ≤ 2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α := by
    have h := min_le_right (min α (1 - α) / 4)
      ((2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α) ^ ((1 : ℝ) / 3))
    have hy : 0 ≤ 2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α := by positivity
    calc ψ ^ 3 ≤ ((2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α) ^ ((1 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ hψ0.le h 3
      _ = 2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
          norm_num
  have hΔH : Δ * H = ψ * H ^ ((2 : ℝ) / 3) := by
    rw [hΔdef, mul_assoc, ← Real.rpow_add_one hH0.ne']
    norm_num
  have hΔ3H : Δ ^ 3 * H = ψ ^ 3 := by
    rw [hΔdef, mul_pow, ← Real.rpow_natCast (H ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hH0.le,
      mul_assoc, ← Real.rpow_add_one hH0.ne']
    norm_num
  have hψH : 2 ≤ ψ * H ^ ((2 : ℝ) / 3) := by
    have h1 : ((2 / ψ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ H ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hH (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    rw [div_le_iff₀ hψ0] at h1
    linarith
  set m := ⌊Δ * H⌋₊ with hm_def
  have hΔH0 : 0 ≤ Δ * H := by positivity
  have hmle : (m : ℝ) ≤ Δ * H := Nat.floor_le hΔH0
  have hmgt : Δ * H < m + 1 := Nat.lt_floor_add_one _
  have hΔq : Δ ≤ 1 / 4 := by linarith
  have hmH : (m : ℝ) ≤ H := by nlinarith
  have hqp : 0 ≤ α + 2 * Δ ∧ α + 2 * Δ ≤ 1 := ⟨by linarith, by linarith⟩
  have hqm : 0 < α - 2 * Δ ∧ α - 2 * Δ < 1 := ⟨by linarith, by linarith⟩
  have hKL : KLf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) ≤ 2 * (1 / 4 - δ) ^ 2 := by
    calc KLf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ))
        ≤ LambdaAlpha' α * m * Δ ^ 2 := (lemmaB4_4 hα0 hα1 hΔ0 hΔle m).2
      _ ≤ LambdaAlpha' α * (Δ * H) * Δ ^ 2 := by gcongr
      _ = LambdaAlpha' α * (Δ ^ 3 * H) := by ring
      _ = LambdaAlpha' α * ψ ^ 3 := by rw [hΔ3H]
      _ ≤ LambdaAlpha' α * (2 * (1 / 4 - δ) ^ 2 / LambdaAlpha' α) := by gcongr
      _ = 2 * (1 / 4 - δ) ^ 2 := by field_simp
  obtain ⟨h1, h2⟩ := bernLaw_prob (m := m) hqp
  obtain ⟨_, h4⟩ := bernLaw_prob (m := m) ⟨hqm.1.le, hqm.2.le⟩
  have hTV : TVf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) ≤ 1 / 4 - δ := by
    calc TVf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ))
        ≤ Real.sqrt (KLf (bernLaw m (α + 2 * Δ)) (bernLaw m (α - 2 * Δ)) / 2) :=
          TVf_le_sqrt_KLf _ _ h1 h2 (bernLaw_pos hqm) h4
      _ ≤ Real.sqrt ((1 / 4 - δ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 4 - δ := Real.sqrt_sq (by linarith)
  obtain ⟨-, htv, -⟩ := lemmaB4_5 (cmax := cmax) hα0 hα1 hΔ0 hΔle A ν m
  have hpm : ((pop2 (hardLaw (α - 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p} ≤ δ :=
    (measureReal_mono fun p hp => DiscAux.discEm_deploysCand A m p hp).trans hneg
  have hpp : ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p}
      ≤ 1 / 4 := by linarith
  set c := cmax * ((1 - γ ^ m) * H) with hc_def
  have hc_half : cmax * (m / 2) ≤ c :=
    mul_le_mul_of_nonneg_left (half_le_one_sub_pow_mul_H hγ0 hγ1 hmH) hc.le
  have hthr : cmax * ψ * H ^ ((2 : ℝ) / 3) / 4 ≤ c := by
    have : ψ * H ^ ((2 : ℝ) / 3) / 4 ≤ m / 2 := by rw [← hΔH]; linarith
    calc cmax * ψ * H ^ ((2 : ℝ) / 3) / 4 = cmax * (ψ * H ^ ((2 : ℝ) / 3) / 4) := by ring
      _ ≤ cmax * (m / 2) := mul_le_mul_of_nonneg_left this hc.le
      _ ≤ c := hc_half
  have hRlow : ∀ᵐ p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν),
      p ∈ {p | discEm A m p}ᶜ → p ∈ {p | c ≤ regDisc A γ (α + 2 * Δ) cmax p} := by
    filter_upwards [DiscAux.stream_prod_support (α + 2 * Δ) cmax ν] with p hp hE
    exact (lemmaB4_3 hα0 hα1 hΔ0 hΔle hc hγ0 hγ1 hmH A p hp hE).1
  have hcompl : ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p}ᶜ
      = 1 - ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p} :=
    probReal_compl_eq_one_sub (DiscAux.measurableSet_discEm A m)
  have hset2 := DiscAux.measureReal_mono_ae' hRlow
  have hset1 : ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real {p | discEm A m p}ᶜ
      ≤ ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real
        {p | cmax * ψ * H ^ ((2 : ℝ) / 3) / 4 ≤ regDisc A γ (α + 2 * Δ) cmax p} := by
    apply DiscAux.measureReal_mono_ae'
    filter_upwards [hRlow] with p hp hE
    exact le_trans hthr (hp hE)
  refine ⟨by linarith, ?_⟩
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (DiscAux.regDisc_nonneg_ae A hγ0 hγ1 (α + 2 * Δ) hc.le ν)
    (DiscAux.integrable_regDisc A hγ0 hγ1 (α + 2 * Δ) hc.le ν) c
  have hc0 : 0 ≤ c := le_trans (by positivity) hthr
  have h34 : 3 / 4 * c ≤ c * ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real
      {p | c ≤ regDisc A γ (α + 2 * Δ) cmax p} := by
    nlinarith
  calc 3 / 16 * cmax * ψ * H ^ ((2 : ℝ) / 3)
      = 3 / 4 * (cmax * ψ * H ^ ((2 : ℝ) / 3) / 4) := by ring
    _ ≤ 3 / 4 * c := by linarith
    _ ≤ _ := h34.trans hmk

/-- **Proposition B.1, Theorem 4** for uniformly `δ`-safe procedures. -/
theorem theorem4H {α δ Δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 8) (hΔ0 : 0 < Δ) (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (hm : 1 ≤ ⌊Real.log (1 / δ) / (8 * LambdaAlpha' α * Δ ^ 2)⌋₊)
    (hH : (⌊Real.log (1 / δ) / (8 * LambdaAlpha' α * Δ ^ 2)⌋₊ : ℝ) ≤ 1 / (1 - γ))
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : DiscUniformlySafe A ν α δ) :
    cmax * (α * (1 - α) * Real.log (1 / δ) / (8192 * Δ ^ 2))
      ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
  exact theorem4H_core hα0 hα1 hδ0 hδ hΔ0 hΔ hc hγ0 hγ1 hm hH A ν
    (lemmaB4_2 hα0 hα1 hΔ0 hΔ hc A ν hsafe)

/-- **Proposition B.1, Theorem 5** for uniformly `δ`-safe procedures. -/
theorem theorem5H {α δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 8) (hc : 0 < cmax) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hH : (2 / psiH α δ) ^ ((3 : ℝ) / 2) ≤ 1 / (1 - γ))
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : DiscUniformlySafe A ν α δ) :
    let Δ := psiH α δ * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3)
    3 / 4 ≤ ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real
        {p | cmax * psiH α δ * (1 / (1 - γ)) ^ ((2 : ℝ) / 3) / 4 ≤ regDisc A γ (α + 2 * Δ) cmax p} ∧
      3 / 16 * cmax * psiH α δ * (1 / (1 - γ)) ^ ((2 : ℝ) / 3)
        ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
  obtain ⟨hΔ0, hΔle⟩ := DiscAux.psiH_Δ hα0 hα1 (by linarith : δ < 1 / 4) hγ0 hγ1
  exact theorem5H_core hα0 hα1 hδ0 hδ hc hγ0 hγ1 hH A ν (lemmaB4_2 hα0 hα1 hΔ0 hΔle hc A ν hsafe)

/-- **Proposition B.2(c)** with Theorem 4: the separated lower bound for uniformly
`(α, δ)`-realized-safe procedures, with `2δ` in place of `δ`. -/
theorem theorem4H_realized {α δ Δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 16) (hΔ0 : 0 < Δ) (hΔ : Δ ≤ min α (1 - α) / 4) (hc : 0 < cmax) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hN : Real.log 2 ≤ 8 * Δ ^ 2 * Ngam γ)
    (hm : 1 ≤ ⌊Real.log (1 / (2 * δ)) / (8 * LambdaAlpha' α * Δ ^ 2)⌋₊)
    (hH : (⌊Real.log (1 / (2 * δ)) / (8 * LambdaAlpha' α * Δ ^ 2)⌋₊ : ℝ) ≤ 1 / (1 - γ))
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : DiscRealizedSafe A ν γ α δ) :
    cmax * (α * (1 - α) * Real.log (1 / (2 * δ)) / (8192 * Δ ^ 2))
      ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
  obtain ⟨h1, h2⟩ := propB2_c hα0 hα1 hΔ0 hΔ hc hγ0 hγ1 hδ0 hδ hN A ν hsafe
  exact theorem4H_core hα0 hα1 (by linarith) (by linarith) hΔ0 hΔ hc hγ0 hγ1 hm hH A ν
    (h1.trans h2)

/-- **Proposition B.2(c)** with Theorem 5: the worst-case lower bound for uniformly
`(α, δ)`-realized-safe procedures, with `2δ` in place of `δ`. -/
theorem theorem5H_realized {α δ γ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 16) (hc : 0 < cmax) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hH : (2 / psiH α (2 * δ)) ^ ((3 : ℝ) / 2) ≤ 1 / (1 - γ))
    (hN : Real.log 2 ≤ 8 * (psiH α (2 * δ) * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3)) ^ 2 * Ngam γ)
    (A : DiscProcedure Ens2 Obs2 Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : DiscRealizedSafe A ν γ α δ) :
    let Δ := psiH α (2 * δ) * (1 / (1 - γ)) ^ (-(1 : ℝ) / 3)
    3 / 4 ≤ ((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν).real
        {p | cmax * psiH α (2 * δ) * (1 / (1 - γ)) ^ ((2 : ℝ) / 3) / 4
          ≤ regDisc A γ (α + 2 * Δ) cmax p} ∧
      3 / 16 * cmax * psiH α (2 * δ) * (1 / (1 - γ)) ^ ((2 : ℝ) / 3)
        ≤ ∫ p, regDisc A γ (α + 2 * Δ) cmax p ∂((pop2 (hardLaw (α + 2 * Δ) cmax)).stream.prod ν) := by
  obtain ⟨hΔ0, hΔle⟩ := DiscAux.psiH_Δ hα0 hα1 (by linarith : 2 * δ < 1 / 4) hγ0 hγ1
  obtain ⟨h1, h2⟩ := propB2_c hα0 hα1 hΔ0 hΔle hc hγ0 hγ1 hδ0 hδ hN A ν hsafe
  exact theorem5H_core hα0 hα1 (by linarith) (by linarith) hc hγ0 hγ1 hH A ν (h1.trans h2)

end Lower

end CertifiedEnsembles
