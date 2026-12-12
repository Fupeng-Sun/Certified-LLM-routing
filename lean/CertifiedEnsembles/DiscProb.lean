import CertifiedEnsembles.DiscMarkov

/-!
# The algorithm on the i.i.d. stream: Lemmas B.2 and B.3 and Proposition B.1

The empirical Bernstein inequality of Audibert, Munos and Szepesvári (2009) as a hypothesis
(`EmpBernsteinIID`, Lemma B.2), the probability of the events `𝒢_H` and `𝒢_H^a` (Lemma B.3), and
the upper bounds of Proposition B.1 as statements about the i.i.d. stream.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace CertifiedEnsembles

/-- **Lemma B.2**, Theorem 1 of Audibert, Munos and Szepesvári (2009), Theor. Comput. Sci. 410,
1876–1902, with `x = log(1/η)`: for `n ≥ 1` i.i.d. samples from a law `μ` on `[lo, hi]` and
`η ∈ (0, 1/3)`, the sample mean deviates from the mean by more than
`σ̂ √(2 log(1/η)/n) + 3 (hi - lo) log(1/η)/n` with probability at most `3η`, where `σ̂²` is the
biased sample variance. This cited result is a hypothesis of the theorems below. -/
def EmpBernsteinIID : Prop :=
  ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ (lo hi : ℝ) (n : ℕ) (η : ℝ),
    1 ≤ n → μ (Set.Icc lo hi)ᶜ = 0 → 0 < η → η < 1 / 3 →
    (Measure.pi (fun _ : Fin n => μ)).real
      {x | Real.sqrt (2 * svar (fun t => if h : t < n then x ⟨t, h⟩ else 0) 0 n
              * Real.log (1 / η) / n)
            + 3 * (hi - lo) * Real.log (1 / η) / n
          < |avg (fun t => if h : t < n then x ⟨t, h⟩ else 0) 0 n - ∫ y, y ∂μ|} ≤ 3 * η

/-! ## Auxiliary results: the law of a block of the stream and measurability -/

namespace DiscProbAux

section Aux

variable {Z : Type*} [MeasurableSpace Z]

theorem integral_mem_Icc (law : Measure Z) [IsProbabilityMeasure law] {f : Z → ℝ}
    (hf : Measurable f) {lo hi : ℝ} (hfb : ∀ z, lo ≤ f z ∧ f z ≤ hi) :
    lo ≤ ∫ z, f z ∂law ∧ ∫ z, f z ∂law ≤ hi := by
  have hint : Integrable f law :=
    Integrable.of_mem_Icc lo hi hf.aemeasurable (ae_of_all _ (fun z => ⟨(hfb z).1, (hfb z).2⟩))
  constructor
  · have := integral_mono (integrable_const lo) hint (fun z => (hfb z).1)
    simpa using this
  · have := integral_mono hint (integrable_const hi) (fun z => (hfb z).2)
    simpa using this

/-- The law of the scores of a block of `n` consecutive queries starting at position `a`. -/
theorem map_block (law : Measure Z) [IsProbabilityMeasure law] {g : Z → ℝ} (hg : Measurable g)
    (a n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => law).map (fun ω (k : Fin n) => g (ω (a + k)))
      = Measure.pi (fun _ : Fin n => law.map g) := by
  have h1 : (fun (ω : ℕ → Z) (k : Fin n) => g (ω (a + k)))
      = (fun (x : Fin n → Z) (k : Fin n) => g (x k)) ∘ (fun (ω : ℕ → Z) (k : Fin n) => ω (a + k)) :=
    rfl
  have hm1 : Measurable (fun (x : Fin n → Z) (k : Fin n) => g (x k)) :=
    measurable_pi_lambda _ (fun k => hg.comp (measurable_pi_apply k))
  have hm2 : Measurable (fun (ω : ℕ → Z) (k : Fin n) => ω (a + k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  have hinj : Function.Injective (fun k : Fin n => a + (k : ℕ)) := by
    intro x y h
    ext
    simpa using h
  haveI : IsProbabilityMeasure (law.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  rw [h1, ← Measure.map_map hm1 hm2,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => law) hinj,
    Measure.infinitePi_map_pi _ (fun _ => hg), Measure.infinitePi_eq_pi]

theorem avg_congr {f g : ℕ → ℝ} {lo hi : ℕ} (h : ∀ t, lo ≤ t → t < hi → f t = g t) :
    avg f lo hi = avg g lo hi := by
  unfold avg
  congr 1
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_Ico] at ht
  exact h t ht.1 ht.2

theorem svar_congr {f g : ℕ → ℝ} {lo hi : ℕ} (h : ∀ t, lo ≤ t → t < hi → f t = g t) :
    svar f lo hi = svar g lo hi := by
  unfold svar
  rw [avg_congr h]
  refine avg_congr (fun t h1 h2 => ?_)
  rw [h t h1 h2]

theorem avg_shift (f : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    avg f lo hi = avg (fun t => f (lo + t)) 0 (hi - lo) := by
  unfold avg
  simp only [Finset.sum_Ico_eq_sum_range, Nat.sub_zero, zero_add, Nat.cast_sub h, Nat.cast_zero,
    sub_zero]

theorem measurable_avg {F : (ℕ → Z) → ℕ → ℝ} (hF : ∀ t, Measurable fun ω => F ω t)
    (lo hi : ℕ) : Measurable fun ω => avg (F ω) lo hi := by
  unfold avg
  exact (Finset.measurable_sum _ (fun t _ => hF t)).div_const _

theorem measurable_svar {F : (ℕ → Z) → ℕ → ℝ} (hF : ∀ t, Measurable fun ω => F ω t)
    (lo hi : ℕ) : Measurable fun ω => svar (F ω) lo hi := by
  unfold svar
  exact measurable_avg (fun t => ((hF t).sub (measurable_avg hF lo hi)).pow_const 2) lo hi

theorem measurable_radH {f : (ℕ → Z) → ℝ} (hf : Measurable f) (D b : ℝ) (m : ℕ) :
    Measurable fun ω => radH D (f ω) b m := by
  unfold radH
  exact ((((measurable_const.mul hf).mul_const D).div_const _).sqrt).add measurable_const

/-- The empirical Bernstein inequality for a block of the stream. -/
theorem eb_stream (hEB : EmpBernsteinIID) (law : Measure Z) [IsProbabilityMeasure law]
    {g : Z → ℝ} (hg : Measurable g) {lo hi : ℝ} (hgb : ∀ z, lo ≤ g z ∧ g z ≤ hi) (a : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 3) :
    (Measure.infinitePi fun _ : ℕ => law).real
      {ω | Real.sqrt (2 * svar (fun t => g (ω (a + t))) 0 n * Real.log (1 / η) / n)
            + 3 * (hi - lo) * Real.log (1 / η) / n
          < |avg (fun t => g (ω (a + t))) 0 n - ∫ z, g z ∂law|} ≤ 3 * η := by
  set φ : (ℕ → Z) → (Fin n → ℝ) := fun ω (k : Fin n) => g (ω (a + k)) with hφ_def
  have hφ : Measurable φ := measurable_pi_lambda _ (fun k => hg.comp (measurable_pi_apply _))
  haveI hμ : IsProbabilityMeasure (law.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hsupp : (law.map g) (Set.Icc lo hi)ᶜ = 0 := by
    rw [Measure.map_apply hg measurableSet_Icc.compl]
    have : g ⁻¹' (Set.Icc lo hi)ᶜ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact hgb z
    rw [this, measure_empty]
  have hEB' := hEB (law.map g) hμ lo hi n η hn hsupp hη0 hη1
  have hint : ∫ y, y ∂(law.map g) = ∫ z, g z ∂law :=
    integral_map hg.aemeasurable aestronglyMeasurable_id
  rw [hint] at hEB'
  set T := {x : Fin n → ℝ | Real.sqrt (2 * svar (fun t => if h : t < n then x ⟨t, h⟩ else 0) 0 n
              * Real.log (1 / η) / n)
            + 3 * (hi - lo) * Real.log (1 / η) / n
          < |avg (fun t => if h : t < n then x ⟨t, h⟩ else 0) 0 n - ∫ z, g z ∂law|} with hT
  have hsub : {ω : ℕ → Z | Real.sqrt (2 * svar (fun t => g (ω (a + t))) 0 n * Real.log (1 / η) / n)
            + 3 * (hi - lo) * Real.log (1 / η) / n
          < |avg (fun t => g (ω (a + t))) 0 n - ∫ z, g z ∂law|} ⊆ φ ⁻¹' T := by
    intro ω hω
    simp only [Set.mem_preimage, hT, Set.mem_setOf_eq] at hω ⊢
    have hc : ∀ t, 0 ≤ t → t < n →
        (fun t => if h : t < n then φ ω ⟨t, h⟩ else 0) t = (fun t => g (ω (a + t))) t := by
      intro t _ ht
      simp [hφ_def, ht]
    rw [avg_congr hc, svar_congr hc]
    exact hω
  calc (Measure.infinitePi fun _ : ℕ => law).real
        {ω | Real.sqrt (2 * svar (fun t => g (ω (a + t))) 0 n * Real.log (1 / η) / n)
            + 3 * (hi - lo) * Real.log (1 / η) / n
          < |avg (fun t => g (ω (a + t))) 0 n - ∫ z, g z ∂law|}
      ≤ (Measure.infinitePi fun _ : ℕ => law).real (φ ⁻¹' T) := measureReal_mono hsub
    _ ≤ ((Measure.infinitePi fun _ : ℕ => law).map φ).real T := by
        rw [measureReal_def, measureReal_def]
        haveI : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ => law).map φ) :=
          Measure.isProbabilityMeasure_map hφ.aemeasurable
        exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hφ.aemeasurable T)
    _ = (Measure.pi fun _ : Fin n => law.map g).real T := by
        rw [hφ_def, map_block law hg a n]
    _ ≤ 3 * η := hEB'

theorem sum_Icc_sub_one (R : ℕ) :
    ∑ j ∈ Finset.Icc 1 R, ((j : ℝ) - 1) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

end Aux

end DiscProbAux

/-- The constants and checkpoints fixed in advance. -/
structure DiscParams where
  γ : ℝ
  R : ℕ
  m : ℕ → ℕ
  J : ℕ → Finset ℕ
  α : ℝ
  D : ℝ
  cmax : ℝ

/-- The standing assumptions on the parameters. -/
structure DiscParams.Valid (Q : DiscParams) : Prop where
  γ_pos : 0 < Q.γ
  γ_lt_one : Q.γ < 1
  one_le_R : 1 ≤ Q.R
  m_zero : Q.m 0 = 0
  m_lt : ∀ i < Q.R, Q.m i < Q.m (i + 1)
  J_sub : ∀ i j, j ∈ Q.J i → i < j ∧ j ≤ Q.R
  α_pos : 0 < Q.α
  α_lt_one : Q.α < 1

/-- The confidence budget `D_H = log(3|𝓔|(5R̄ + R̄²)/(2δ))` of (B.1). -/
noncomputable def budgetH (E : Type*) [Fintype E] (δ : ℝ) (Rbar : ℕ) : ℝ :=
  Real.log (3 * Fintype.card E * (5 * Rbar + Rbar ^ 2) / (2 * δ))

namespace DiscProbAux

theorem budget_pos (E : Type*) [Fintype E] [Nonempty E] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Rbar : ℕ} (hR : 1 ≤ Rbar) : 0 < budgetH E δ Rbar := by
  unfold budgetH
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity)]
  have hE : (1 : ℝ) ≤ Fintype.card E := by
    have : 0 < Fintype.card E := Fintype.card_pos
    exact_mod_cast this
  have hRb : (1 : ℝ) ≤ Rbar := by exact_mod_cast hR
  have hK : (6 : ℝ) ≤ 5 * Rbar + Rbar ^ 2 := by nlinarith
  have : (6 : ℝ) ≤ Fintype.card E * (5 * Rbar + Rbar ^ 2) := by nlinarith
  nlinarith

theorem m_strict {Q : DiscParams} (hQ : Q.Valid) :
    ∀ i j, i < j → j ≤ Q.R → Q.m i < Q.m j := by
  intro i j hij hjR
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact (ih h (by omega)).trans (hQ.m_lt k (by omega))
    · subst h
      exact hQ.m_lt i (by omega)

end DiscProbAux

namespace DiscPopulation

variable {E Z : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace Z]

/-- The run of the algorithm on the realized stream `ω`. -/
noncomputable def run (P : DiscPopulation E Z) (Q : DiscParams) (ω : ℕ → Z) : DiscModel E where
  γ := Q.γ
  R := Q.R
  m := Q.m
  J := Q.J
  α := Q.α
  D := Q.D
  cmax := Q.cmax
  triv := P.triv
  a := fun e t => P.ga e (ω t)
  c := fun e t => P.gc e (ω t)
  call := fun t => P.gcall (ω t)
  aμ := P.aμ
  cμ := P.cμ
  oμ := P.oμ

theorem run_valid {P : DiscPopulation E Z} [IsProbabilityMeasure P.law] {Q : DiscParams}
    (hP : P.Valid Q.cmax) (hQ : Q.Valid) (hD : 0 ≤ Q.D) (ω : ℕ → Z) : (P.run Q ω).Valid := by
  have hcmax : 0 ≤ Q.cmax :=
    (hP.c_nonneg P.triv (ω 0)).trans ((hP.c_le_call _ _).trans (hP.call_le _))
  have ha : ∀ e z, 0 ≤ P.ga e z ∧ P.ga e z ≤ 1 := fun e z => by
    rcases hP.a_bin e z with h | h <;> rw [h] <;> norm_num
  have hc : ∀ e z, 0 ≤ P.gc e z ∧ P.gc e z ≤ Q.cmax :=
    fun e z => ⟨hP.c_nonneg e z, (hP.c_le_call e z).trans (hP.call_le z)⟩
  have ho : ∀ e z, 0 ≤ P.gcall z - P.gc e z ∧ P.gcall z - P.gc e z ≤ Q.cmax :=
    fun e z => ⟨by linarith [hP.c_le_call e z], by linarith [hP.call_le z, hP.c_nonneg e z]⟩
  exact
    { γ_pos := hQ.γ_pos
      γ_lt_one := hQ.γ_lt_one
      one_le_R := hQ.one_le_R
      m_zero := hQ.m_zero
      m_lt := hQ.m_lt
      J_sub := hQ.J_sub
      α_pos := hQ.α_pos
      α_lt_one := hQ.α_lt_one
      D_nonneg := hD
      cmax_nonneg := hcmax
      a_bin := fun e t => hP.a_bin e (ω t)
      a_triv := fun t => hP.a_triv (ω t)
      c_nonneg := fun e t => hP.c_nonneg e (ω t)
      c_le_call := fun e t => hP.c_le_call e (ω t)
      call_le := fun t => hP.call_le (ω t)
      aμ_mem := fun e => DiscProbAux.integral_mem_Icc P.law (hP.meas_a e) (ha e)
      aμ_triv := by
        show ∫ z, P.ga P.triv z ∂P.law = 1
        simp [hP.a_triv]
      cμ_mem := fun e => DiscProbAux.integral_mem_Icc P.law (hP.meas_c e) (hc e)
      oμ_mem := fun e =>
        DiscProbAux.integral_mem_Icc P.law (hP.meas_call.sub (hP.meas_c e)) (ho e) }

/-- **Lemma B.3**, probability: `Pr(𝒢_H) ≥ 1 - δ` and `Pr(𝒢_H^a) ≥ 1 - 2δ/(5 + R̄)`. -/
theorem lemmaB3_prob (hEB : EmpBernsteinIID) {P : DiscPopulation E Z} [IsProbabilityMeasure P.law]
    {Q : DiscParams} (hP : P.Valid Q.cmax) (hQ : Q.Valid) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Rbar : ℕ} (hR : Q.R ≤ Rbar) (hD : Q.D = budgetH E δ Rbar) :
    MeasurableSet {ω | (P.run Q ω).Good} ∧ 1 - δ ≤ P.stream.real {ω | (P.run Q ω).Good} ∧
    MeasurableSet {ω | (P.run Q ω).GoodAgree} ∧
      1 - 2 * δ / (5 + Rbar) ≤ P.stream.real {ω | (P.run Q ω).GoodAgree} := by
  classical
  haveI hstream : IsProbabilityMeasure P.stream := by
    unfold DiscPopulation.stream
    infer_instance
  have hEpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨P.triv⟩
  set N : ℝ := (Fintype.card E : ℝ) with hN_def
  have hN : 1 ≤ N := by
    rw [hN_def]
    exact_mod_cast hEpos
  have hR1 : 1 ≤ Q.R := hQ.one_le_R
  have hRb : (1 : ℝ) ≤ Rbar := by exact_mod_cast hR1.trans hR
  have hRR : (Q.R : ℝ) ≤ Rbar := by exact_mod_cast hR
  have hR1' : (1 : ℝ) ≤ Q.R := by exact_mod_cast hR1
  set K : ℝ := 5 * (Rbar : ℝ) + (Rbar : ℝ) ^ 2 with hK_def
  have hK : 6 ≤ K := by nlinarith
  set η : ℝ := 2 * δ / (3 * N * K) with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 3 := by
    rw [hη_def, div_lt_iff₀ (by positivity)]
    nlinarith
  have hlogη : Real.log (1 / η) = Q.D := by
    rw [hD]
    unfold budgetH
    congr 1
    rw [hη_def]
    field_simp
    simp only [hN_def, hK_def]
    ring
  have hmpos : ∀ i, 1 ≤ i → i ≤ Q.R → 1 ≤ Q.m i := by
    intro i hi hiR
    have := DiscProbAux.m_strict hQ 0 i (by omega) hiR
    rw [hQ.m_zero] at this
    omega
  have ha : ∀ e z, 0 ≤ P.ga e z ∧ P.ga e z ≤ 1 := fun e z => by
    rcases hP.a_bin e z with h | h <;> rw [h] <;> norm_num
  have hc : ∀ e z, 0 ≤ P.gc e z ∧ P.gc e z ≤ Q.cmax :=
    fun e z => ⟨hP.c_nonneg e z, (hP.c_le_call e z).trans (hP.call_le z)⟩
  have ho : ∀ e z, 0 ≤ P.gcall z - P.gc e z ∧ P.gcall z - P.gc e z ≤ Q.cmax :=
    fun e z => ⟨by linarith [hP.c_le_call e z], by linarith [hP.call_le z, hP.c_nonneg e z]⟩
  -- the statements at the checkpoints
  have hA : ∀ i, 1 ≤ i → i ≤ Q.R → ∀ e,
      P.stream.real {ω | (P.run Q ω).radA i e < |(P.run Q ω).aHat i e - P.aμ e|} ≤ 3 * η := by
    intro i hi hiR e
    have hm := hmpos i hi hiR
    have heb := DiscProbAux.eb_stream hEB P.law (hP.meas_a e) (ha e) 0 hm hη0 hη1
    refine le_trans (measureReal_mono ?_) heb
    intro ω hω
    simp only [Set.mem_setOf_eq, zero_add] at hω ⊢
    have hsv : svar (fun t => P.ga e (ω t)) 0 (Q.m i)
        = avg (fun t => P.ga e (ω t)) 0 (Q.m i) * (1 - avg (fun t => P.ga e (ω t)) 0 (Q.m i)) :=
      svar_of_binary (by omega) (fun t _ => hP.a_bin e (ω t))
    rw [hsv, hlogη, sub_zero]
    exact hω
  have hC : ∀ i, 1 ≤ i → i ≤ Q.R → ∀ e,
      P.stream.real {ω | (P.run Q ω).radC i e < |(P.run Q ω).cHat i e - P.cμ e|} ≤ 3 * η := by
    intro i hi hiR e
    have hm := hmpos i hi hiR
    have heb := DiscProbAux.eb_stream hEB P.law (hP.meas_c e) (hc e) 0 hm hη0 hη1
    refine le_trans (measureReal_mono ?_) heb
    intro ω hω
    simp only [Set.mem_setOf_eq, zero_add] at hω ⊢
    rw [hlogη, sub_zero]
    exact hω
  have hO : ∀ i, 1 ≤ i → i ≤ Q.R → ∀ e,
      P.stream.real {ω | (P.run Q ω).radO i e < |(P.run Q ω).oHat i e - P.oμ e|} ≤ 3 * η := by
    intro i hi hiR e
    have hm := hmpos i hi hiR
    have heb := DiscProbAux.eb_stream hEB P.law (hP.meas_call.sub (hP.meas_c e)) (ho e) 0 hm
      hη0 hη1
    refine le_trans (measureReal_mono ?_) heb
    intro ω hω
    simp only [Set.mem_setOf_eq, zero_add] at hω ⊢
    rw [hlogη, sub_zero]
    exact hω
  -- the statements for the blocks
  have hB : ∀ i j, 1 ≤ i → i < j → j ≤ Q.R → ∀ e,
      P.stream.real {ω | radH Q.D (1 / 4) 1 (Q.m j - Q.m i)
        < |(P.run Q ω).aBlock i j e - P.aμ e|} ≤ 3 * η := by
    intro i j hi hij hjR e
    have hlt := DiscProbAux.m_strict hQ i j hij hjR
    have hn : 1 ≤ Q.m j - Q.m i := by omega
    have heb := DiscProbAux.eb_stream hEB P.law (hP.meas_a e) (ha e) (Q.m i) hn hη0 hη1
    refine le_trans (measureReal_mono ?_) heb
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hav : (P.run Q ω).aBlock i j e = avg (fun t => P.ga e (ω (Q.m i + t))) 0 (Q.m j - Q.m i) :=
      DiscProbAux.avg_shift (fun t => P.ga e (ω t)) hlt.le
    rw [hav] at hω
    have hsv : svar (fun t => P.ga e (ω (Q.m i + t))) 0 (Q.m j - Q.m i) ≤ (1 - 0) ^ 2 / 4 :=
      svar_le_of_mem_Icc (by omega) (fun t _ => ha e (ω (Q.m i + t)))
    have hD0 : 0 ≤ Q.D := hlogη ▸ Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
    rw [hlogη]
    refine lt_of_le_of_lt ?_ hω
    unfold radH
    rw [sub_zero]
    gcongr
    linarith
  -- measurability
  have hmA : ∀ i e, Measurable fun ω : ℕ → Z => (P.run Q ω).aHat i e := fun i e =>
    DiscProbAux.measurable_avg (F := fun ω t => P.ga e (ω t))
      (fun t => (hP.meas_a e).comp (measurable_pi_apply t)) 0 (Q.m i)
  have hmC : ∀ i e, Measurable fun ω : ℕ → Z => (P.run Q ω).cHat i e := fun i e =>
    DiscProbAux.measurable_avg (F := fun ω t => P.gc e (ω t))
      (fun t => (hP.meas_c e).comp (measurable_pi_apply t)) 0 (Q.m i)
  have hmO : ∀ i e, Measurable fun ω : ℕ → Z => (P.run Q ω).oHat i e := fun i e =>
    DiscProbAux.measurable_avg (F := fun ω t => P.gcall (ω t) - P.gc e (ω t))
      (fun t => (hP.meas_call.comp (measurable_pi_apply t)).sub
        ((hP.meas_c e).comp (measurable_pi_apply t))) 0 (Q.m i)
  have hmRA : ∀ i e, Measurable fun ω : ℕ → Z => (P.run Q ω).radA i e := fun i e =>
    DiscProbAux.measurable_radH ((hmA i e).mul (measurable_const.sub (hmA i e))) _ _ _
  have hmRC : ∀ i e, Measurable fun ω : ℕ → Z => (P.run Q ω).radC i e := fun i e =>
    DiscProbAux.measurable_radH (DiscProbAux.measurable_svar (F := fun ω t => P.gc e (ω t))
      (fun t => (hP.meas_c e).comp (measurable_pi_apply t)) 0 (Q.m i)) _ _ _
  have hmRO : ∀ i e, Measurable fun ω : ℕ → Z => (P.run Q ω).radO i e := fun i e =>
    DiscProbAux.measurable_radH
      (DiscProbAux.measurable_svar (F := fun ω t => P.gcall (ω t) - P.gc e (ω t))
        (fun t => (hP.meas_call.comp (measurable_pi_apply t)).sub
          ((hP.meas_c e).comp (measurable_pi_apply t))) 0 (Q.m i)) _ _ _
  have hmB : ∀ i j e, Measurable fun ω : ℕ → Z => (P.run Q ω).aBlock i j e := fun i j e =>
    DiscProbAux.measurable_avg (F := fun ω t => P.ga e (ω t))
      (fun t => (hP.meas_a e).comp (measurable_pi_apply t)) (Q.m i) (Q.m j)
  have hcst : ∀ (p : (ℕ → Z) → Prop), (∀ x y, p x = p y) → Measurable p :=
    fun p hp => measurable_const' hp
  have hmGA : MeasurableSet {ω | (P.run Q ω).GoodAgree} := by
    refine measurableSet_setOf.mpr ?_
    unfold DiscModel.GoodAgree
    refine Measurable.forall (fun i => Measurable.imp (hcst _ (fun _ _ => rfl))
      (Measurable.imp (hcst _ (fun _ _ => rfl)) (Measurable.forall (fun e => ?_))))
    exact measurableSet_setOf.mp
      (measurableSet_le ((hmA i e).sub measurable_const).abs (hmRA i e))
  have hmG : MeasurableSet {ω | (P.run Q ω).Good} := by
    refine measurableSet_setOf.mpr ?_
    unfold DiscModel.Good
    refine Measurable.and ?_ ?_
    · refine Measurable.forall (fun i => Measurable.imp (hcst _ (fun _ _ => rfl))
        (Measurable.imp (hcst _ (fun _ _ => rfl)) (Measurable.forall (fun e => ?_))))
      refine Measurable.and ?_ (Measurable.and ?_ ?_)
      · exact measurableSet_setOf.mp
          (measurableSet_le ((hmA i e).sub measurable_const).abs (hmRA i e))
      · exact measurableSet_setOf.mp
          (measurableSet_le ((hmC i e).sub measurable_const).abs (hmRC i e))
      · exact measurableSet_setOf.mp
          (measurableSet_le ((hmO i e).sub measurable_const).abs (hmRO i e))
    · refine Measurable.forall (fun i => Measurable.forall (fun j =>
        Measurable.imp (hcst _ (fun _ _ => rfl)) (Measurable.imp (hcst _ (fun _ _ => rfl))
          (Measurable.imp (hcst _ (fun _ _ => rfl)) (Measurable.forall (fun e => ?_))))))
      exact measurableSet_setOf.mp
        (measurableSet_le ((hmB i j e).sub measurable_const).abs
          (measurable_const' (fun _ _ => rfl)))
  -- the union bound
  set bA : ℕ → E → Set (ℕ → Z) :=
    fun i e => {ω | (P.run Q ω).radA i e < |(P.run Q ω).aHat i e - P.aμ e|} with hbA
  set bC : ℕ → E → Set (ℕ → Z) :=
    fun i e => {ω | (P.run Q ω).radC i e < |(P.run Q ω).cHat i e - P.cμ e|} with hbC
  set bO : ℕ → E → Set (ℕ → Z) :=
    fun i e => {ω | (P.run Q ω).radO i e < |(P.run Q ω).oHat i e - P.oμ e|} with hbO
  set bB : ℕ → ℕ → E → Set (ℕ → Z) := fun i j e =>
    {ω | radH Q.D (1 / 4) 1 (Q.m j - Q.m i) < |(P.run Q ω).aBlock i j e - P.aμ e|} with hbB
  have hA' : ∀ i, 1 ≤ i → i ≤ Q.R → ∀ e, P.stream.real (bA i e) ≤ 3 * η := hA
  have hB' : ∀ i j, 1 ≤ i → i < j → j ≤ Q.R → ∀ e, P.stream.real (bB i j e) ≤ 3 * η := hB
  have h3 : ∀ i, 1 ≤ i → i ≤ Q.R → ∀ e,
      P.stream.real (bA i e ∪ bC i e ∪ bO i e) ≤ 9 * η := by
    intro i hi hiR e
    have h1 := measureReal_union_le (μ := P.stream) (bA i e ∪ bC i e) (bO i e)
    have h2 := measureReal_union_le (μ := P.stream) (bA i e) (bC i e)
    have k1 : P.stream.real (bA i e) ≤ 3 * η := hA i hi hiR e
    have k2 : P.stream.real (bC i e) ≤ 3 * η := hC i hi hiR e
    have k3 : P.stream.real (bO i e) ≤ 3 * η := hO i hi hiR e
    linarith
  have hsubGA : {ω | (P.run Q ω).GoodAgree}ᶜ
      ⊆ ⋃ i ∈ Finset.Icc 1 Q.R, ⋃ e ∈ (Finset.univ : Finset E), bA i e := by
    intro ω hω
    by_contra hnot
    apply hω
    intro i hi hiR e
    have h : ω ∉ bA i e := fun h => hnot (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hiR⟩,
      Set.mem_iUnion₂.mpr ⟨e, Finset.mem_univ e, h⟩⟩)
    simp only [hbA, Set.mem_setOf_eq, not_lt] at h
    exact h
  have hsubG : {ω | (P.run Q ω).Good}ᶜ ⊆
      (⋃ i ∈ Finset.Icc 1 Q.R, ⋃ e ∈ (Finset.univ : Finset E), (bA i e ∪ bC i e ∪ bO i e)) ∪
      (⋃ j ∈ Finset.Icc 1 Q.R, ⋃ i ∈ Finset.Ico 1 j, ⋃ e ∈ (Finset.univ : Finset E),
        bB i j e) := by
    intro ω hω
    by_contra hnot
    apply hω
    refine ⟨fun i hi hiR e => ?_, fun i j hi hij hjR e => ?_⟩
    · have hmem : ∀ x, x ∈ bA i e ∪ bC i e ∪ bO i e → ω = x → False := by
        intro x hx hxω
        subst hxω
        exact hnot (Or.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hiR⟩,
          Set.mem_iUnion₂.mpr ⟨e, Finset.mem_univ e, hx⟩⟩))
      have hA2 : ω ∉ bA i e := fun h => hmem ω (Or.inl (Or.inl h)) rfl
      have hC2 : ω ∉ bC i e := fun h => hmem ω (Or.inl (Or.inr h)) rfl
      have hO2 : ω ∉ bO i e := fun h => hmem ω (Or.inr h) rfl
      simp only [hbA, hbC, hbO, Set.mem_setOf_eq, not_lt] at hA2 hC2 hO2
      exact ⟨hA2, hC2, hO2⟩
    · have hB2 : ω ∉ bB i j e := fun h => hnot (Or.inr (Set.mem_iUnion₂.mpr
        ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjR⟩, Set.mem_iUnion₂.mpr
          ⟨i, Finset.mem_Ico.mpr ⟨hi, hij⟩, Set.mem_iUnion₂.mpr ⟨e, Finset.mem_univ e, h⟩⟩⟩))
      simp only [hbB, Set.mem_setOf_eq, not_lt] at hB2
      exact hB2
  have hGcompl : P.stream.real {ω | (P.run Q ω).Good}ᶜ ≤ δ := by
    refine (measureReal_mono hsubG (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have h1 : P.stream.real (⋃ i ∈ Finset.Icc 1 Q.R, ⋃ e ∈ (Finset.univ : Finset E),
        (bA i e ∪ bC i e ∪ bO i e)) ≤ (Q.R : ℝ) * (N * (9 * η)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ i ∈ Finset.Icc 1 Q.R, P.stream.real (⋃ e ∈ (Finset.univ : Finset E),
            (bA i e ∪ bC i e ∪ bO i e))
          ≤ ∑ i ∈ Finset.Icc 1 Q.R, N * (9 * η) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [Finset.mem_Icc] at hi
            refine (measureReal_biUnion_finset_le _ _).trans ?_
            calc ∑ e ∈ (Finset.univ : Finset E), P.stream.real (bA i e ∪ bC i e ∪ bO i e)
                ≤ ∑ e ∈ (Finset.univ : Finset E), 9 * η :=
                  Finset.sum_le_sum (fun e _ => h3 i hi.1 hi.2 e)
              _ = N * (9 * η) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Q.R : ℝ) * (N * (9 * η)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have h2 : P.stream.real (⋃ j ∈ Finset.Icc 1 Q.R, ⋃ i ∈ Finset.Ico 1 j,
        ⋃ e ∈ (Finset.univ : Finset E), bB i j e)
          ≤ (Q.R : ℝ) * ((Q.R : ℝ) - 1) / 2 * (N * (3 * η)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ j ∈ Finset.Icc 1 Q.R, P.stream.real (⋃ i ∈ Finset.Ico 1 j,
            ⋃ e ∈ (Finset.univ : Finset E), bB i j e)
          ≤ ∑ j ∈ Finset.Icc 1 Q.R, ((j : ℝ) - 1) * (N * (3 * η)) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [Finset.mem_Icc] at hj
            refine (measureReal_biUnion_finset_le _ _).trans ?_
            calc ∑ i ∈ Finset.Ico 1 j, P.stream.real (⋃ e ∈ (Finset.univ : Finset E), bB i j e)
                ≤ ∑ i ∈ Finset.Ico 1 j, N * (3 * η) := by
                  refine Finset.sum_le_sum (fun i hi => ?_)
                  rw [Finset.mem_Ico] at hi
                  refine (measureReal_biUnion_finset_le _ _).trans ?_
                  calc ∑ e ∈ (Finset.univ : Finset E), P.stream.real (bB i j e)
                      ≤ ∑ e ∈ (Finset.univ : Finset E), 3 * η :=
                        Finset.sum_le_sum (fun e _ => hB' i j hi.1 hi.2 hj.2 e)
                    _ = N * (3 * η) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ = ((j : ℝ) - 1) * (N * (3 * η)) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hj.1,
                    Nat.cast_one]
        _ = (Q.R : ℝ) * ((Q.R : ℝ) - 1) / 2 * (N * (3 * η)) := by
            rw [← Finset.sum_mul, DiscProbAux.sum_Icc_sub_one]
    have hfin : (Q.R : ℝ) * (N * (9 * η)) + (Q.R : ℝ) * ((Q.R : ℝ) - 1) / 2 * (N * (3 * η))
        ≤ δ := by
      have heq : (Q.R : ℝ) * (N * (9 * η)) + (Q.R : ℝ) * ((Q.R : ℝ) - 1) / 2 * (N * (3 * η))
          = δ * (5 * Q.R + (Q.R : ℝ) ^ 2) / K := by
        rw [hη_def]
        field_simp
        ring
      rw [heq, div_le_iff₀ (by linarith)]
      have : 5 * (Q.R : ℝ) + (Q.R : ℝ) ^ 2 ≤ K := by
        rw [hK_def]
        nlinarith
      nlinarith
    linarith
  have hGAcompl : P.stream.real {ω | (P.run Q ω).GoodAgree}ᶜ ≤ 2 * δ / (5 + Rbar) := by
    refine (measureReal_mono hsubGA (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ i ∈ Finset.Icc 1 Q.R, P.stream.real (⋃ e ∈ (Finset.univ : Finset E), bA i e)
        ≤ ∑ i ∈ Finset.Icc 1 Q.R, N * (3 * η) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [Finset.mem_Icc] at hi
          refine (measureReal_biUnion_finset_le _ _).trans ?_
          calc ∑ e ∈ (Finset.univ : Finset E), P.stream.real (bA i e)
              ≤ ∑ e ∈ (Finset.univ : Finset E), 3 * η :=
                Finset.sum_le_sum (fun e _ => hA' i hi.1 hi.2 e)
            _ = N * (3 * η) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Q.R : ℝ) * (N * (3 * η)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      _ ≤ 2 * δ / (5 + Rbar) := by
          have heq : (Q.R : ℝ) * (N * (3 * η)) = 2 * δ * Q.R / K := by
            rw [hη_def]
            field_simp
          rw [heq, hK_def, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ ((Rbar : ℝ) - Q.R) * (2 * δ * (5 + Rbar)) := by
            apply mul_nonneg <;> nlinarith
          nlinarith
  refine ⟨hmG, ?_, hmGA, ?_⟩
  · have := measureReal_compl (μ := P.stream) hmG
    rw [probReal_univ] at this
    linarith
  · have := measureReal_compl (μ := P.stream) hmGA
    rw [probReal_univ] at this
    linarith

/-- **Proposition B.1**, agreement: for any choice of the incumbents, on an event of probability at
least `1 - 2δ/(5 + R̄)`, the deployed ensemble satisfies `a(ê) ≥ α`, and the expected discounted
agreement given the information at the time of commitment is at least `α`. -/
theorem propB1_agreement (hEB : EmpBernsteinIID) {P : DiscPopulation E Z}
    [IsProbabilityMeasure P.law] {Q : DiscParams} (hP : P.Valid Q.cmax) (hQ : Q.Valid) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar) (hD : Q.D = budgetH E δ Rbar)
    (inc : (ℕ → Z) → ℕ → E) (hinc : ∀ ω, (P.run Q ω).IsIncumbent (inc ω)) :
    ∃ G : Set (ℕ → Z), MeasurableSet G ∧ 1 - 2 * δ / (5 + Rbar) ≤ P.stream.real G ∧
      ∀ ω ∈ G, Q.α ≤ P.aμ ((P.run Q ω).ehat (inc ω)) ∧ Q.α ≤ (P.run Q ω).expAgr (inc ω) := by
  obtain ⟨_, _, hmGA, hpGA⟩ := lemmaB3_prob hEB hP hQ hδ0 hδ1 hR hD
  haveI : Nonempty E := ⟨P.triv⟩
  have hDpos : 0 < Q.D := hD ▸ DiscProbAux.budget_pos E hδ0 hδ1 (hQ.one_le_R.trans hR)
  refine ⟨{ω | (P.run Q ω).GoodAgree}, hmGA, hpGA, fun ω hω => ?_⟩
  exact DiscModel.agreement (run_valid hP hQ hDpos.le ω) hω (inc ω) (hinc ω)

/-- **Proposition B.1**, Lemmas 2 and 3 and Theorem 2: with the checkpoints of Section 4.3 and
`m† = ⌈λ (H² D_H)^{1/3}⌉`, for every minimizer `e†` of `c(e)` over the ensembles with
`a(e) ≥ α + Γ_H`, on an event of probability at least `1 - δ` the conclusions of Lemma 3 hold and
`J_γ - H c(e†)` is at most `c_max (1 - γ^{m†}) H + 2 γ^{m†} H rad_H(c_max²/4, c_max; m†)`, which is at
most the explicit rate. -/
theorem propB1_regret (hEB : EmpBernsteinIID) {P : DiscPopulation E Z}
    [IsProbabilityMeasure P.law] {Q : DiscParams} (hP : P.Valid Q.cmax) (hQ : Q.Valid) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar) (hD : Q.D = budgetH E δ Rbar)
    {β lam : ℝ} {m1 : ℕ} (hlam : 0 < lam)
    (hlad : IsLadder Q.R Q.m Q.J β m1 (capOf lam (1 / (1 - Q.γ)) Q.D))
    (inc : (ℕ → Z) → ℕ → E) (hinc : ∀ ω, (P.run Q ω).IsIncumbent (inc ω)) (edag : E)
    (hdag : Q.α + 2 * radH Q.D (1 / 4) 1 (capOf lam (1 / (1 - Q.γ)) Q.D) ≤ P.aμ edag)
    (hdagmin : ∀ e, Q.α + 2 * radH Q.D (1 / 4) 1 (capOf lam (1 / (1 - Q.γ)) Q.D) ≤ P.aμ e →
      P.cμ edag ≤ P.cμ e) :
    ∃ G : Set (ℕ → Z), MeasurableSet G ∧ 1 - δ ≤ P.stream.real G ∧ ∀ ω ∈ G,
      (∀ j ∈ (P.run Q ω).J ((P.run Q ω).tau (inc ω)), ∀ e,
        (P.run Q ω).inL ((P.run Q ω).tau (inc ω)) j e → e ≠ (P.run Q ω).ehat (inc ω) →
        Q.γ ^ Q.m ((P.run Q ω).tau (inc ω)) * (1 / (1 - Q.γ)) * P.cμ ((P.run Q ω).ehat (inc ω))
          ≤ (P.run Q ω).Ccont ((P.run Q ω).tau (inc ω)) j e) ∧
      (P.run Q ω).Jalg (inc ω) - 1 / (1 - Q.γ) * P.cμ edag
        ≤ Q.cmax * (1 - Q.γ ^ capOf lam (1 / (1 - Q.γ)) Q.D) * (1 / (1 - Q.γ))
          + 2 * Q.γ ^ capOf lam (1 / (1 - Q.γ)) Q.D * (1 / (1 - Q.γ))
            * radH Q.D (Q.cmax ^ 2 / 4) Q.cmax (capOf lam (1 / (1 - Q.γ)) Q.D) ∧
      (P.run Q ω).Jalg (inc ω) - 1 / (1 - Q.γ) * P.cμ edag
        ≤ Q.cmax * ((lam + Real.sqrt (2 / lam)) * ((1 / (1 - Q.γ)) ^ 2 * Q.D) ^ ((1 : ℝ) / 3)
          + 6 / lam * ((1 / (1 - Q.γ)) * Q.D ^ 2) ^ ((1 : ℝ) / 3) + 1) := by
  obtain ⟨hmG, hpG, _, _⟩ := lemmaB3_prob hEB hP hQ hδ0 hδ1 hR hD
  haveI : Nonempty E := ⟨P.triv⟩
  have hDpos : 0 < Q.D := hD ▸ DiscProbAux.budget_pos E hδ0 hδ1 (hQ.one_le_R.trans hR)
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure P.law
  have hcmax : 0 ≤ Q.cmax :=
    (hP.c_nonneg P.triv z0).trans ((hP.c_le_call _ _).trans (hP.call_le _))
  refine ⟨{ω | (P.run Q ω).Good}, hmG, hpG, fun ω hω => ?_⟩
  have hv := run_valid hP hQ hDpos.le ω
  have h6 := DiscModel.thm2_det hv hlad hω (inc ω) (hinc ω) edag hdag hdagmin
  refine ⟨?_, h6, ?_⟩
  · intro j hj e he hne
    have h := DiscModel.lemma3 hv hω (inc ω) (hinc ω) hj he hne
    have h1 := (WithTop.coe_le_coe.mpr h.1).trans (h.2.1.trans h.2.2)
    exact WithTop.coe_le_coe.mp h1
  · refine h6.trans ?_
    have hH : 0 < 1 / (1 - Q.γ) := by
      have := hQ.γ_lt_one
      apply div_pos one_pos
      linarith
    have hcap1 : 1 ≤ capOf lam (1 / (1 - Q.γ)) Q.D := by
      unfold capOf
      rw [Nat.one_le_ceil_iff]
      exact mul_pos hlam (Real.rpow_pos_of_pos (by positivity) _)
    exact DiscModel.thm2_rate hQ.γ_pos hQ.γ_lt_one hDpos hlam hcmax hcap1

/-- **Proposition B.1**, Theorem 3: with the checkpoints of Section 4.3 and an instance separated
with margin `Δ ∈ (0, 1]` around the cheapest feasible ensemble `e⋆` (with `α` in place of `α_R`),
if `m₁ ≤ m_Δ ≤ m†` for `m_Δ = ⌈100 D_H/Δ²⌉`, then on an event of probability at least `1 - δ` the
algorithm stops at or before the first checkpoint at or beyond `m_Δ`, `m_τ ≤ β m_Δ + 1` and
`Reg_γ ≤ c_max (2β m_Δ + 1)`. -/
theorem propB1_separated (hEB : EmpBernsteinIID) {P : DiscPopulation E Z}
    [IsProbabilityMeasure P.law] {Q : DiscParams} (hP : P.Valid Q.cmax) (hQ : Q.Valid) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar) (hD : Q.D = budgetH E δ Rbar)
    {β lam : ℝ} {m1 : ℕ} (hlam : 0 < lam)
    (hlad : IsLadder Q.R Q.m Q.J β m1 (capOf lam (1 / (1 - Q.γ)) Q.D))
    (inc : (ℕ → Z) → ℕ → E) (hinc : ∀ ω, (P.run Q ω).IsIncumbent (inc ω)) (estar : E)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hstar_min : ∀ e, Q.α ≤ P.aμ e → P.cμ estar ≤ P.cμ e)
    (hsep_star : Q.α + Δ ≤ P.aμ estar)
    (hsep : ∀ e, e ≠ estar → P.aμ e ≤ Q.α - Δ ∨ P.cμ estar + Δ * Q.cmax ≤ P.cμ e)
    (hm1 : m1 ≤ ⌈100 * Q.D / Δ ^ 2⌉₊) (hcap : ⌈100 * Q.D / Δ ^ 2⌉₊ ≤ capOf lam (1 / (1 - Q.γ)) Q.D) :
    ∃ G : Set (ℕ → Z), MeasurableSet G ∧ 1 - δ ≤ P.stream.real G ∧ ∀ ω ∈ G,
      (P.run Q ω).tau (inc ω) ≤ firstAtLeast Q.m Q.R (⌈100 * Q.D / Δ ^ 2⌉₊ : ℝ) ∧
      (Q.m ((P.run Q ω).tau (inc ω)) : ℝ) ≤ β * ⌈100 * Q.D / Δ ^ 2⌉₊ + 1 ∧
      (P.run Q ω).Jalg (inc ω) - 1 / (1 - Q.γ) * P.cμ estar
        ≤ Q.cmax * (2 * β * ⌈100 * Q.D / Δ ^ 2⌉₊ + 1) := by
  obtain ⟨hmG, hpG, _, _⟩ := lemmaB3_prob hEB hP hQ hδ0 hδ1 hR hD
  haveI : Nonempty E := ⟨P.triv⟩
  have hDpos : 0 < Q.D := hD ▸ DiscProbAux.budget_pos E hδ0 hδ1 (hQ.one_le_R.trans hR)
  refine ⟨{ω | (P.run Q ω).Good}, hmG, hpG, fun ω hω => ?_⟩
  have hv := run_valid hP hQ hDpos.le ω
  exact DiscModel.thm3_det hv hlad hω (inc ω) (hinc ω) estar hΔ0 hΔ1 hstar_min hsep_star hsep
    hm1 hcap

end DiscPopulation

end CertifiedEnsembles
