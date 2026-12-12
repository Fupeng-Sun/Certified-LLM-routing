import CertifiedEnsembles.DiscDet

/-!
# The i.i.d. stream: Lemma B.1 and Proposition B.2(a), (b)

The queries `Z_0, Z_1, …` are i.i.d. with law `P.law` on a measurable space `Z`, and every score is
a measurable function of the query. An explore-then-commit procedure decides after every number `m`
of fully observed queries whether to stop and which ensemble to deploy, based on the first `m`
queries and on its internal randomization `w`, drawn from a probability measure `ν`.

`IsFm m S` says that the event `S` lies in `𝓕_m = σ(Z_0, …, Z_{m-1}, W)`, and `IsFN N S` that `S`
lies in the σ-algebra `𝓕_N` of a random time `N`. Lemma B.1(a) and Proposition B.2(a), (b) are
stated in integrated form: a conditional expectation given `𝓕_M` is characterized by its integrals
over the events of `𝓕_M`.

Positions are `0, 1, 2, …`; position `t` carries the weight `γ^t`.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace CertifiedEnsembles

/-! ## Auxiliary results: splitting the stream and Hoeffding's inequality for discounted sums -/

namespace DiscMarkovAux

open scoped ENNReal NNReal

section Split

variable {Z : Type*}

/-- The first `m` queries of a stream. -/
def sRestr (m : ℕ) (ω : ℕ → Z) : Fin m → Z := fun k => ω k

/-- The queries of a stream from position `m` on. -/
def sShift (m : ℕ) (ω : ℕ → Z) : ℕ → Z := fun t => ω (m + t)

/-- The concatenation of a block of `m` queries and a stream. -/
def sJoin (m : ℕ) (y : Fin m → Z) (ω' : ℕ → Z) : ℕ → Z :=
  fun t => if h : t < m then y ⟨t, h⟩ else ω' (t - m)

theorem sJoin_restr_shift (m : ℕ) (ω : ℕ → Z) : sJoin m (sRestr m ω) (sShift m ω) = ω := by
  funext t
  unfold sJoin sRestr sShift
  split_ifs with h
  · rfl
  · congr 1
    omega

@[simp] theorem sJoin_fin (m : ℕ) (y : Fin m → Z) (ω' : ℕ → Z) :
    (fun k : Fin m => sJoin m y ω' k) = y := by
  funext k
  simp [sJoin, k.isLt]

@[simp] theorem sJoin_add (m : ℕ) (y : Fin m → Z) (ω' : ℕ → Z) (t : ℕ) :
    sJoin m y ω' (m + t) = ω' t := by
  simp [sJoin]

theorem sJoin_agree (m : ℕ) (y : Fin m → Z) (ω₁ ω₂ : ℕ → Z) :
    ∀ t < m, sJoin m y ω₁ t = sJoin m y ω₂ t := by
  intro t ht
  simp [sJoin, ht]

variable [MeasurableSpace Z]

theorem measurable_sRestr (m : ℕ) : Measurable (sRestr (Z := Z) m) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem measurable_sShift (m : ℕ) : Measurable (sShift (Z := Z) m) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem measurable_sJoin (m : ℕ) :
    Measurable (fun q : (Fin m → Z) × (ℕ → Z) => sJoin m q.1 q.2) := by
  refine measurable_pi_lambda _ (fun t => ?_)
  unfold sJoin
  by_cases h : t < m
  · simp only [h, dif_pos]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [h, dif_neg, not_false_eq_true]
    exact (measurable_pi_apply _).comp measurable_snd

variable (law : Measure Z) [IsProbabilityMeasure law]

theorem map_sRestr (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => law).map (sRestr m) = Measure.pi fun _ : Fin m => law := by
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => law)
    (f := fun k : Fin m => (k : ℕ)) Fin.val_injective

theorem map_sShift (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => law).map (sShift m)
      = Measure.infinitePi fun _ : ℕ => law :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => law)
    (f := fun t : ℕ => m + t) (fun a b hab => by simpa using hab)

theorem indepFun_sRestr_sShift (m : ℕ) :
    IndepFun (sRestr m) (sShift m) (Measure.infinitePi fun _ : ℕ => law) := by
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Z) => ω i) (Measure.infinitePi fun _ : ℕ => law) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => law) (X := fun _ => id) (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hi
  have hind := indep_iSup_of_disjoint
    (fun i => (measurable_pi_apply i).comap_le) hi
    (S := {i | i < m}) (T := {i | m ≤ i})
    (by
      rw [Set.disjoint_left]
      intro i hi hj
      simp only [Set.mem_setOf_eq] at hi hj
      omega)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
  · refine Measurable.comap_le ?_
    refine @measurable_pi_lambda _ _ _
      (⨆ i ∈ {i | i < m}, MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance) _ _
      (fun k => ?_)
    refine Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun i (_ : i ∈ {i | i < m}) =>
      MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance) (k : ℕ) (by simp)
  · refine Measurable.comap_le ?_
    refine @measurable_pi_lambda _ _ _
      (⨆ i ∈ {i | m ≤ i}, MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance) _ _
      (fun t => ?_)
    refine Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun i (_ : i ∈ {i | m ≤ i}) =>
      MeasurableSpace.comap (fun ω : ℕ → Z => ω i) inferInstance) (m + t) (by simp)

theorem map_sRestr_sShift (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => law).map (fun ω => (sRestr m ω, sShift m ω))
      = (Measure.pi fun _ : Fin m => law).prod (Measure.infinitePi fun _ : ℕ => law) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_sRestr m).aemeasurable
    (measurable_sShift m).aemeasurable).mp (indepFun_sRestr_sShift law m), map_sRestr,
    map_sShift]

/-- The stream is the concatenation of an independent block of `m` queries and an independent
stream. -/
theorem lintegral_split (m : ℕ) {f : (ℕ → Z) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(Measure.infinitePi fun _ : ℕ => law)
      = ∫⁻ y, ∫⁻ ω', f (sJoin m y ω') ∂(Measure.infinitePi fun _ : ℕ => law)
          ∂(Measure.pi fun _ : Fin m => law) := by
  have h1 : ∫⁻ ω, f ω ∂(Measure.infinitePi fun _ : ℕ => law)
      = ∫⁻ ω, (fun q : (Fin m → Z) × (ℕ → Z) => f (sJoin m q.1 q.2)) (sRestr m ω, sShift m ω)
          ∂(Measure.infinitePi fun _ : ℕ => law) := by
    simp only [sJoin_restr_shift]
  rw [h1, ← lintegral_map (f := fun q : (Fin m → Z) × (ℕ → Z) => f (sJoin m q.1 q.2))
    (hf.comp (measurable_sJoin m))
    ((measurable_sRestr m).prodMk (measurable_sShift m)), map_sRestr_sShift]
  exact lintegral_prod (fun q : (Fin m → Z) × (ℕ → Z) => f (sJoin m q.1 q.2))
    (hf.comp (measurable_sJoin m)).aemeasurable

/-- The measure of an event of `(ℕ → Z) × Ω` as an iterated integral over the internal
randomization, the first `m` queries and the queries from position `m` on. -/
theorem measure_prod_split {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (m : ℕ) {K : Set ((ℕ → Z) × Ω)} (hK : MeasurableSet K) :
    ((Measure.infinitePi fun _ : ℕ => law).prod ν) K
      = ∫⁻ w, ∫⁻ y, (Measure.infinitePi fun _ : ℕ => law) {ω' | (sJoin m y ω', w) ∈ K}
          ∂(Measure.pi fun _ : Fin m => law) ∂ν := by
  rw [Measure.prod_apply_symm hK]
  refine lintegral_congr (fun w => ?_)
  have hKw : MeasurableSet ((fun x => (x, w)) ⁻¹' K) := measurable_prodMk_right hK
  rw [← lintegral_indicator_one hKw, lintegral_split law m (measurable_one.indicator hKw)]
  refine lintegral_congr (fun y => ?_)
  have hm : MeasurableSet {ω' | (sJoin m y ω', w) ∈ K} :=
    ((measurable_sJoin m).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const hK
  rw [← lintegral_indicator_one hm]
  rfl

end Split

section Hoeffding

variable {Z : Type*} [MeasurableSpace Z] (law : Measure Z) [IsProbabilityMeasure law]

theorem integral_coord {f : Z → ℝ} (hf : Measurable f) (t : ℕ) :
    ∫ ω, f (ω t) ∂(Measure.infinitePi fun _ : ℕ => law) = ∫ z, f z ∂law := by
  have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => law) (φ := fun ω : ℕ → Z => ω t)
    (measurable_pi_apply t).aemeasurable (f := f)
    (by rw [Measure.infinitePi_map_eval]; exact hf.aestronglyMeasurable)
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm

theorem integral_mem_Icc {f : Z → ℝ} (hf : Measurable f) {lo hi : ℝ}
    (hfb : ∀ z, lo ≤ f z ∧ f z ≤ hi) : lo ≤ ∫ z, f z ∂law ∧ ∫ z, f z ∂law ≤ hi := by
  have hint : Integrable f law :=
    Integrable.of_mem_Icc lo hi hf.aemeasurable (ae_of_all _ (fun z => ⟨(hfb z).1, (hfb z).2⟩))
  constructor
  · have := integral_mono (integrable_const lo) hint (fun z => (hfb z).1)
    simpa using this
  · have := integral_mono hint (integrable_const hi) (fun z => (hfb z).2)
    simpa using this

theorem geom_sq_sum_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, (γ ^ 2) ^ t ≤ 1 / (1 - γ ^ 2) := by
  have h0 : 0 ≤ γ ^ 2 := by positivity
  have h1 : γ ^ 2 < 1 := by nlinarith
  have hs := summable_geometric_of_lt_one h0 h1
  calc ∑ t ∈ Finset.range n, (γ ^ 2) ^ t ≤ ∑' t, (γ ^ 2) ^ t :=
        hs.sum_le_tsum _ (fun t _ => by positivity)
    _ = 1 / (1 - γ ^ 2) := by rw [tsum_geometric_of_lt_one h0 h1, one_div]

/-- Hoeffding's inequality for the partial discounted sums. -/
theorem hoeffding_partial {f : Z → ℝ} (hf : Measurable f) {lo hi : ℝ} (hlohi : lo < hi)
    (hfb : ∀ z, lo ≤ f z ∧ f z ≤ hi) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi fun _ : ℕ => law).real
      {ω | ε ≤ ∑ t ∈ Finset.range n, γ ^ t * (f (ω t) - ∫ z, f z ∂law)}
      ≤ Real.exp (-2 * ε ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2) := by
  set c := ∫ z, f z ∂law with hc
  have hcb := integral_mem_Icc law hf hfb
  rw [← hc] at hcb
  set μ := Measure.infinitePi fun _ : ℕ => law with hμ
  let X : ℕ → (ℕ → Z) → ℝ := fun t ω => γ ^ t * (f (ω t) - c)
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ => law) (X := fun t z => γ ^ t * (f z - c))
      (fun t => (hf.sub_const c).const_mul _)
  have hsub : ∀ t ∈ Finset.range n, HasSubgaussianMGF (X t)
      ((‖γ ^ t * (hi - c) - γ ^ t * (lo - c)‖₊ / 2) ^ 2) μ := by
    intro t _
    apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    · exact (((hf.comp (measurable_pi_apply t)).sub_const c).const_mul _).aemeasurable
    · refine ae_of_all _ (fun ω => ?_)
      have hγt : 0 < γ ^ t := pow_pos hγ0 t
      constructor
      · show γ ^ t * (lo - c) ≤ γ ^ t * (f (ω t) - c)
        have := (hfb (ω t)).1
        gcongr
      · show γ ^ t * (f (ω t) - c) ≤ γ ^ t * (hi - c)
        have := (hfb (ω t)).2
        gcongr
    · show ∫ ω, γ ^ t * (f (ω t) - c) ∂μ = 0
      rw [integral_const_mul, integral_sub, integral_coord law hf t, integral_const]
      · simp only [probReal_univ, one_smul, ← hc, sub_self, mul_zero]
      · exact Integrable.of_mem_Icc lo hi (hf.comp (measurable_pi_apply t)).aemeasurable
          (ae_of_all _ (fun ω => ⟨(hfb (ω t)).1, (hfb (ω t)).2⟩))
      · exact integrable_const c
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  refine h.trans ?_
  rw [Real.exp_le_exp]
  have hS : ((∑ t ∈ Finset.range n, (‖γ ^ t * (hi - c) - γ ^ t * (lo - c)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)
      = (hi - lo) ^ 2 / 4 * ∑ t ∈ Finset.range n, (γ ^ 2) ^ t := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Real.norm_eq_abs, show γ ^ t * (hi - c) - γ ^ t * (lo - c) = γ ^ t * (hi - lo) by ring,
      abs_of_nonneg (by have := pow_pos hγ0 t; nlinarith)]
    ring
  rw [hS]
  have hG1 : 1 ≤ ∑ t ∈ Finset.range n, (γ ^ 2) ^ t := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have : 0 ≤ ∑ i ∈ Finset.range k, (γ ^ 2) ^ (i + 1) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hG2 := geom_sq_sum_le hγ0 hγ1 n
  have hd : 0 < hi - lo := sub_pos.mpr hlohi
  have hg2 : 0 < 1 - γ ^ 2 := by nlinarith
  set G := ∑ t ∈ Finset.range n, (γ ^ 2) ^ t
  have hGpos : 0 < G := by linarith
  have key : 2 * ε ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2
      ≤ ε ^ 2 / (2 * ((hi - lo) ^ 2 / 4 * G)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hG' : G * (1 - γ ^ 2) ≤ 1 := by
      rw [le_div_iff₀ hg2] at hG2
      linarith
    have : 0 ≤ ε ^ 2 * (hi - lo) ^ 2 := by positivity
    nlinarith
  have e1 : -2 * ε ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2
      = -(2 * ε ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2) := by ring
  rw [e1, neg_div]
  linarith

theorem summable_disc {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℕ → ℝ} {B : ℝ}
    (hx : ∀ t, |x t| ≤ B) : Summable (fun t => γ ^ t * x t) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0.le hγ1).mul_right B)
    (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hγ0 t)]
  exact mul_le_mul_of_nonneg_left (hx t) (pow_pos hγ0 t).le

theorem tsum_disc_const {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (B : ℝ) :
    ∑' t, γ ^ t * B = B / (1 - γ) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0.le hγ1]
  field_simp

theorem tail_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℕ → ℝ} {B : ℝ}
    (hx : ∀ t, |x t| ≤ B) (n : ℕ) :
    |∑' t, γ ^ t * x t - ∑ t ∈ Finset.range n, γ ^ t * x t| ≤ γ ^ n * (B / (1 - γ)) := by
  have hs := summable_disc hγ0 hγ1 hx
  rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hs' : Summable (fun k => γ ^ (k + n) * x (k + n)) := (summable_nat_add_iff n).mpr hs
  have hB : ∀ k, |γ ^ (k + n) * x (k + n)| ≤ γ ^ n * (γ ^ k * B) := by
    intro k
    rw [abs_mul, abs_of_pos (pow_pos hγ0 _), pow_add]
    have := mul_le_mul_of_nonneg_left (hx (k + n)) (pow_pos hγ0 (k + n)).le
    rw [pow_add] at this
    linarith
  have hsB : Summable (fun k => γ ^ n * (γ ^ k * B)) :=
    ((summable_geometric_of_lt_one hγ0.le hγ1).mul_right B).mul_left _
  calc |∑' k, γ ^ (k + n) * x (k + n)| ≤ ∑' k, |γ ^ (k + n) * x (k + n)| := by
        have := norm_tsum_le_tsum_norm (f := fun k => γ ^ (k + n) * x (k + n)) hs'.abs
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' k, γ ^ n * (γ ^ k * B) := Summable.tsum_le_tsum hB hs'.abs hsB
    _ = γ ^ n * (B / (1 - γ)) := by rw [tsum_mul_left, tsum_disc_const hγ0 hγ1]

/-- Hoeffding's inequality for the discounted sum, upper tail. -/
theorem hoeffding_disc_upper {f : Z → ℝ} (hf : Measurable f) {lo hi : ℝ} (hlohi : lo < hi)
    (hfb : ∀ z, lo ≤ f z ∧ f z ≤ hi) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s : ℝ}
    (hs : 0 < s) :
    (Measure.infinitePi fun _ : ℕ => law).real
      {ω | s ≤ ∑' t, γ ^ t * (f (ω t) - ∫ z, f z ∂law)}
      ≤ Real.exp (-2 * s ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2) := by
  set c := ∫ z, f z ∂law with hc
  have hcb := integral_mem_Icc law hf hfb
  rw [← hc] at hcb
  have hx : ∀ (ω : ℕ → Z) t, |f (ω t) - c| ≤ hi - lo := fun ω t =>
    abs_sub_le_iff.mpr ⟨by linarith [(hfb (ω t)).2, hcb.1], by linarith [(hfb (ω t)).1, hcb.2]⟩
  set e : ℕ → ℝ := fun n => γ ^ n * ((hi - lo) / (1 - γ)) with he
  have hbound : ∀ n, 1 ≤ n → e n ≤ s →
      (Measure.infinitePi fun _ : ℕ => law).real
        {ω | s ≤ ∑' t, γ ^ t * (f (ω t) - c)}
        ≤ Real.exp (-2 * (s - e n) ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2) := by
    intro n hn hen
    calc (Measure.infinitePi fun _ : ℕ => law).real {ω | s ≤ ∑' t, γ ^ t * (f (ω t) - c)}
        ≤ (Measure.infinitePi fun _ : ℕ => law).real
            {ω | s - e n ≤ ∑ t ∈ Finset.range n, γ ^ t * (f (ω t) - c)} := by
          refine measureReal_mono (fun ω hω => ?_)
          simp only [Set.mem_setOf_eq] at hω ⊢
          have := tail_bound hγ0 hγ1 (hx ω) n
          have h2 := (abs_le.mp this).2
          simp only [he]
          linarith
      _ ≤ _ := hoeffding_partial law hf hlohi hfb hγ0 hγ1 hn (by linarith)
  have hcont : Continuous
      (fun x : ℝ => Real.exp (-2 * (s - x) ^ 2 * (1 - γ ^ 2) / (hi - lo) ^ 2)) := by
    fun_prop
  have he0 : Filter.Tendsto e Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const ((hi - lo) / (1 - γ))
    simpa [he] using this
  have htend := (hcont.tendsto 0).comp he0
  simp only [sub_zero] at htend
  refine ge_of_tendsto htend ?_
  have hev : ∀ᶠ n in Filter.atTop, e n < s := he0.eventually (gt_mem_nhds hs)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn1 hn2
  exact hbound n hn2 hn1.le

/-- Hoeffding's inequality for the discounted sum, two-sided, for scores in `[0, b]`. -/
theorem hoeffding_disc_abs {f : Z → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 < b)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ b) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s : ℝ} (hs : 0 < s) :
    (Measure.infinitePi fun _ : ℕ => law).real
      {ω | s < |(∑' t, γ ^ t * f (ω t)) - 1 / (1 - γ) * ∫ z, f z ∂law|}
      ≤ 2 * Real.exp (-2 * s ^ 2 * (1 - γ ^ 2) / b ^ 2) := by
  set c := ∫ z, f z ∂law with hc
  have hsumf : ∀ ω : ℕ → Z, Summable (fun t => γ ^ t * f (ω t)) := fun ω =>
    summable_disc hγ0 hγ1 (B := b) (fun t => by rw [abs_of_nonneg (hfb _).1]; exact (hfb _).2)
  have hsumc : Summable (fun t => γ ^ t * c) :=
    (summable_geometric_of_lt_one hγ0.le hγ1).mul_right c
  have hY : ∀ ω : ℕ → Z, (∑' t, γ ^ t * f (ω t)) - 1 / (1 - γ) * c
      = ∑' t, γ ^ t * (f (ω t) - c) := by
    intro ω
    simp_rw [mul_sub]
    rw [(hsumf ω).tsum_sub hsumc, tsum_disc_const hγ0 hγ1]
    ring
  have hneg : ∀ ω : ℕ → Z, -(∑' t, γ ^ t * (f (ω t) - c))
      = ∑' t, γ ^ t * (-f (ω t) - ∫ z, -f z ∂law) := by
    intro ω
    rw [← tsum_neg]
    congr 1
    funext t
    simp only [integral_neg, ← hc]
    ring
  have hup := hoeffding_disc_upper law hf (lo := 0) (hi := b) hb hfb hγ0 hγ1 hs
  have hlo := hoeffding_disc_upper law hf.neg (lo := -b) (hi := 0) (by linarith)
    (fun z => ⟨by linarith [(hfb z).2], by linarith [(hfb z).1]⟩) hγ0 hγ1 hs
  rw [← hc] at hup
  have hb1 : (b - 0) = b := by ring
  have hb2 : (0 - -b) = b := by ring
  rw [hb1] at hup
  rw [hb2] at hlo
  calc (Measure.infinitePi fun _ : ℕ => law).real
        {ω | s < |(∑' t, γ ^ t * f (ω t)) - 1 / (1 - γ) * c|}
      ≤ (Measure.infinitePi fun _ : ℕ => law).real
          ({ω | s ≤ ∑' t, γ ^ t * (f (ω t) - c)} ∪
            {ω | s ≤ ∑' t, γ ^ t * (-f (ω t) - ∫ z, -f z ∂law)}) := by
        refine measureReal_mono (fun ω hω => ?_)
        simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
        rw [hY ω] at hω
        rw [← hneg ω]
        rcases lt_abs.mp hω with h | h
        · left; exact h.le
        · right; exact h.le
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

end Hoeffding

section Markov

/-! ### The stream after a fixed time is a fresh stream, independent of the past -/

open Filter Topology

theorem measurable_tsum_of_summable {X : Type*} [MeasurableSpace X] {h : ℕ → X → ℝ}
    (hh : ∀ k, Measurable (h k)) (hs : ∀ x, Summable (fun k => h k x)) :
    Measurable (fun x => ∑' k, h k x) := by
  refine measurable_of_tendsto_metrizable (f := fun n x => ∑ k ∈ Finset.range n, h k x)
    (fun n => Finset.measurable_sum _ (fun k _ => hh k)) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (hs x).hasSum.tendsto_sum_nat

theorem abs_tsum_disc_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℕ → ℝ} {B : ℝ}
    (hx : ∀ t, |x t| ≤ B) : |∑' t, γ ^ t * x t| ≤ B / (1 - γ) := by
  have := tail_bound hγ0 hγ1 hx 0
  simpa using this

theorem integrable_tsum_disc {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {h : ℕ → X → ℝ}
    (hh : ∀ k, Measurable (h k)) {C : ℝ} (hC : ∀ k x, |h k x| ≤ C) :
    Integrable (fun x => ∑' k, γ ^ k * h k x) ρ := by
  refine Integrable.of_mem_Icc (-(C / (1 - γ))) (C / (1 - γ))
    (measurable_tsum_of_summable (fun k => (hh k).const_mul _)
      (fun x => summable_disc hγ0 hγ1 (fun k => hC k x))).aemeasurable
    (ae_of_all _ (fun x => ?_))
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_tsum_disc_le hγ0 hγ1 (fun k => hC k x))
  exact ⟨h1, h2⟩

theorem integral_tsum_disc {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {h : ℕ → X → ℝ}
    (hh : ∀ k, Measurable (h k)) {C : ℝ} (hC : ∀ k x, |h k x| ≤ C) :
    ∫ x, ∑' k, γ ^ k * h k x ∂ρ = ∑' k, γ ^ k * ∫ x, h k x ∂ρ := by
  have hint : ∀ k, Integrable (fun x => γ ^ k * h k x) ρ := by
    intro k
    refine Integrable.of_mem_Icc (-(γ ^ k * C)) (γ ^ k * C) ((hh k).const_mul _).aemeasurable
      (ae_of_all _ (fun x => ?_))
    obtain ⟨h1, h2⟩ := abs_le.mp (hC k x)
    have hg : 0 < γ ^ k := pow_pos hγ0 k
    constructor <;> nlinarith
  have hsum : Summable (fun k => ∫ x, ‖γ ^ k * h k x‖ ∂ρ) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun x => norm_nonneg _))
      (fun k => ?_) ((summable_geometric_of_lt_one hγ0.le hγ1).mul_right C)
    have h1 : ∫ x, ‖γ ^ k * h k x‖ ∂ρ ≤ ∫ _x, γ ^ k * C ∂ρ :=
      integral_mono (hint k).norm (integrable_const _) (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hγ0 k)]
        exact mul_le_mul_of_nonneg_left (hC k x) (pow_pos hγ0 k).le)
    rwa [integral_const, probReal_univ, one_smul] at h1
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr (fun k => integral_const_mul _ _)

theorem tsum_disc_ite {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (d : ℕ) (a : ℝ) :
    (1 - γ) * ∑' k, γ ^ k * (if k < d then (1 : ℝ) else a) = 1 - γ ^ d * (1 - a) := by
  have hb : ∀ k, |(if k < d then (1 : ℝ) else a)| ≤ 1 + |a| := by
    intro k
    split_ifs
    · rw [abs_one]
      linarith [abs_nonneg a]
    · linarith
  have hs := summable_disc hγ0 hγ1 hb
  rw [← hs.sum_add_tsum_nat_add d]
  have h1 : ∑ k ∈ Finset.range d, γ ^ k * (if k < d then (1 : ℝ) else a)
      = ∑ k ∈ Finset.range d, γ ^ k :=
    Finset.sum_congr rfl (fun k hk => by rw [if_pos (Finset.mem_range.mp hk), mul_one])
  have h2 : ∑' k, γ ^ (k + d) * (if k + d < d then (1 : ℝ) else a)
      = γ ^ d * (a / (1 - γ)) := by
    have : ∀ k, γ ^ (k + d) * (if k + d < d then (1 : ℝ) else a) = γ ^ d * (γ ^ k * a) := by
      intro k
      rw [if_neg (by omega), pow_add]
      ring
    rw [tsum_congr this, tsum_mul_left, tsum_disc_const hγ0 hγ1]
  have hne : γ - 1 ≠ 0 := by linarith
  have hne' : 1 - γ ≠ 0 := by linarith
  rw [h1, h2, geom_sum_eq (ne_of_lt hγ1)]
  field_simp
  ring

theorem measurable_of_countable_index {ι X : Type*} [Countable ι] [MeasurableSpace X]
    {κ : X → ι} (hκ : ∀ i, MeasurableSet {x | κ x = i}) {F : ι → X → ℝ}
    (hF : ∀ i, Measurable (F i)) : Measurable (fun x => F (κ x) x) := by
  intro U hU
  have : (fun x => F (κ x) x) ⁻¹' U = ⋃ i, ({x | κ x = i} ∩ F i ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨κ x, rfl, hx⟩
    · rintro ⟨i, rfl, hx⟩
      exact hx
  rw [this]
  exact MeasurableSet.iUnion (fun i => (hκ i).inter (hF i hU))

theorem measurableSet_of_countable_index {ι X : Type*} [Countable ι] [MeasurableSpace X]
    {κ : X → ι} (hκ : ∀ i, MeasurableSet {x | κ x = i}) {T : ι → Set X}
    (hT : ∀ i, MeasurableSet (T i)) : MeasurableSet {x | x ∈ T (κ x)} := by
  have : {x | x ∈ T (κ x)} = ⋃ i, ({x | κ x = i} ∩ T i) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨κ x, rfl, hx⟩
    · rintro ⟨i, rfl, hx⟩
      exact hx
  rw [this]
  exact MeasurableSet.iUnion (fun i => (hκ i).inter (hT i))

variable {Z : Type*} [MeasurableSpace Z] {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Z] in
theorem sRestr_sJoin (m : ℕ) (y : Fin m → Z) (ω' : ℕ → Z) : sRestr m (sJoin m y ω') = y :=
  sJoin_fin m y ω'

omit [MeasurableSpace Z] in
theorem sShift_sJoin (m : ℕ) (y : Fin m → Z) (ω' : ℕ → Z) : sShift m (sJoin m y ω') = ω' := by
  funext t
  exact sJoin_add m y ω' t

/-- The first `n` queries with the internal randomization, and the queries from position `n` on. -/
def sPhi (n : ℕ) (p : (ℕ → Z) × Ω) : ((Fin n → Z) × Ω) × (ℕ → Z) :=
  ((sRestr n p.1, p.2), sShift n p.1)

theorem measurable_sPhi (n : ℕ) : Measurable (sPhi (Z := Z) (Ω := Ω) n) :=
  (((measurable_sRestr n).comp measurable_fst).prodMk measurable_snd).prodMk
    ((measurable_sShift n).comp measurable_fst)

variable (law : Measure Z) [IsProbabilityMeasure law] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem map_sPhi (n : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => law).prod ν).map (sPhi n)
      = ((Measure.pi fun _ : Fin n => law).prod ν).prod
          (Measure.infinitePi fun _ : ℕ => law) := by
  symm
  refine Measure.prod_eq (fun K T hK hT => ?_)
  have hpre : MeasurableSet (sPhi n ⁻¹' (K ×ˢ T)) := measurable_sPhi n (hK.prod hT)
  have hT' : (Measure.infinitePi fun _ : ℕ => law) T ≠ ⊤ := measure_ne_top _ _
  rw [Measure.map_apply (measurable_sPhi n) (hK.prod hT), measure_prod_split law ν n hpre,
    Measure.prod_apply_symm hK, ← lintegral_mul_const' _ _ hT']
  refine lintegral_congr (fun w => ?_)
  have hKw : MeasurableSet ((fun y => (y, w)) ⁻¹' K) := measurable_prodMk_right hK
  rw [← lintegral_indicator_one hKw, ← lintegral_mul_const' _ _ hT']
  refine lintegral_congr (fun y => ?_)
  by_cases hyw : (y, w) ∈ K
  · have e1 : {ω' | (sJoin n y ω', w) ∈ sPhi n ⁻¹' (K ×ˢ T)} = T := by
      ext ω'
      simp [sPhi, sRestr_sJoin, sShift_sJoin, hyw]
    rw [e1, Set.indicator_of_mem (show y ∈ (fun y => (y, w)) ⁻¹' K from hyw), Pi.one_apply,
      one_mul]
  · have e1 : {ω' | (sJoin n y ω', w) ∈ sPhi n ⁻¹' (K ×ˢ T)} = ∅ := by
      ext ω'
      simp [sPhi, sRestr_sJoin, sShift_sJoin, hyw]
    rw [e1, Set.indicator_of_notMem (show y ∉ (fun y => (y, w)) ⁻¹' K from hyw),
      measure_empty, zero_mul]

theorem measure_sPhi_preimage (n : ℕ) {T : Set (((Fin n → Z) × Ω) × (ℕ → Z))}
    (hT : MeasurableSet T) :
    ((Measure.infinitePi fun _ : ℕ => law).prod ν) (sPhi n ⁻¹' T)
      = ∫⁻ q, (Measure.infinitePi fun _ : ℕ => law) (Prod.mk q ⁻¹' T)
          ∂((Measure.pi fun _ : Fin n => law).prod ν) := by
  rw [← Measure.map_apply (measurable_sPhi n) hT, map_sPhi law ν n, Measure.prod_apply hT]

theorem measure_sRestr_mem (n : ℕ) {B : Set ((Fin n → Z) × Ω)} (hB : MeasurableSet B) :
    ((Measure.infinitePi fun _ : ℕ => law).prod ν)
        {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ B}
      = ((Measure.pi fun _ : Fin n => law).prod ν) B := by
  have : {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ B}
      = sPhi n ⁻¹' (B ×ˢ Set.univ) := by
    ext p
    simp only [sPhi, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    exact Iff.rfl
  rw [this, ← Measure.map_apply (measurable_sPhi n) (hB.prod MeasurableSet.univ), map_sPhi,
    Measure.prod_prod, measure_univ, mul_one]

theorem integral_sPhi (n : ℕ) {G : ((Fin n → Z) × Ω) × (ℕ → Z) → ℝ} (hG : Measurable G)
    {C : ℝ} (hGb : ∀ x, |G x| ≤ C) :
    ∫ p, G (sPhi n p) ∂((Measure.infinitePi fun _ : ℕ => law).prod ν)
      = ∫ q, ∫ ω', G (q, ω') ∂(Measure.infinitePi fun _ : ℕ => law)
          ∂((Measure.pi fun _ : Fin n => law).prod ν) := by
  rw [← integral_map (measurable_sPhi n).aemeasurable hG.aestronglyMeasurable, map_sPhi law ν n]
  refine integral_prod G ?_
  exact Integrable.of_mem_Icc (-C) C hG.aemeasurable
    (ae_of_all _ (fun x => ⟨(abs_le.mp (hGb x)).1, (abs_le.mp (hGb x)).2⟩))

/-- The integral over an event of `𝓕_n` of a function of the past and of the stream after `n`. -/
theorem setIntegral_markov (n : ℕ) {B : Set ((Fin n → Z) × Ω)} (hB : MeasurableSet B)
    {G : ((Fin n → Z) × Ω) × (ℕ → Z) → ℝ} (hG : Measurable G) {C : ℝ}
    (hGb : ∀ x, |G x| ≤ C) (hG0 : ∀ x, x.1 ∉ B → G x = 0) {f : (ℕ → Z) × Ω → ℝ}
    (hfG : ∀ p : (ℕ → Z) × Ω, (sRestr n p.1, p.2) ∈ B → f p = G (sPhi n p)) :
    ∫ p in {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ B}, f p
        ∂((Measure.infinitePi fun _ : ℕ => law).prod ν)
      = ∫ q, ∫ ω', G (q, ω') ∂(Measure.infinitePi fun _ : ℕ => law)
          ∂((Measure.pi fun _ : Fin n => law).prod ν) := by
  have hS : MeasurableSet {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ B} :=
    (((measurable_sRestr n).comp measurable_fst).prodMk measurable_snd) hB
  rw [← integral_indicator hS, ← integral_sPhi law ν n hG hGb]
  refine integral_congr_ae (ae_of_all _ (fun p => ?_))
  by_cases hp : (sRestr n p.1, p.2) ∈ B
  · rw [Set.indicator_of_mem
      (show p ∈ {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ B} from hp)]
    exact hfG p hp
  · rw [Set.indicator_of_notMem
      (show p ∉ {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ B} from hp)]
    exact (hG0 (sPhi n p) hp).symm

end Markov

end DiscMarkovAux

/-- The law of the queries and the scores of the ensembles as functions of a query. -/
structure DiscPopulation (E Z : Type*) [MeasurableSpace Z] where
  law : Measure Z
  triv : E
  ga : E → Z → ℝ
  gc : E → Z → ℝ
  gcall : Z → ℝ

namespace DiscPopulation

variable {E Z : Type*} [MeasurableSpace Z] (P : DiscPopulation E Z)

/-- Measurable scores with agreement indicators in `{0,1}`, `a_0 = 1` and `0 ≤ c_e ≤ c^all ≤ c_max`. -/
structure Valid (cmax : ℝ) : Prop where
  meas_a : ∀ e, Measurable (P.ga e)
  meas_c : ∀ e, Measurable (P.gc e)
  meas_call : Measurable P.gcall
  a_bin : ∀ e z, P.ga e z = 0 ∨ P.ga e z = 1
  a_triv : ∀ z, P.ga P.triv z = 1
  c_nonneg : ∀ e z, 0 ≤ P.gc e z
  c_le_call : ∀ e z, P.gc e z ≤ P.gcall z
  call_le : ∀ z, P.gcall z ≤ cmax

/-- The means `a(e)`, `c(e)` and `o(e)` of the scores. -/
noncomputable def aμ (e : E) : ℝ := ∫ z, P.ga e z ∂P.law
noncomputable def cμ (e : E) : ℝ := ∫ z, P.gc e z ∂P.law
noncomputable def oμ (e : E) : ℝ := ∫ z, (P.gcall z - P.gc e z) ∂P.law

/-- The law of the i.i.d. stream `(Z_t)_{t ≥ 0}`. -/
noncomputable def stream [IsProbabilityMeasure P.law] : Measure (ℕ → Z) :=
  Measure.infinitePi (fun _ : ℕ => P.law)

end DiscPopulation

/-- An explore-then-commit procedure on the discounted stream. After `m` fully observed queries
`ω 0, …, ω (m-1)` and with internal randomization `w`, it either continues (`none`) or stops and
deploys an ensemble (`some e`). -/
structure DiscProcedure (E Z Ω : Type*) [MeasurableSpace Z] [MeasurableSpace Ω] where
  dec : ℕ → (ℕ → Z) → Ω → Option E
  /-- The ensemble assigned if the procedure never stops; it plays no role. -/
  dflt : E
  adapted : ∀ m (ω ω' : ℕ → Z) w, (∀ t < m, ω t = ω' t) → dec m ω w = dec m ω' w
  meas : ∀ m (x : Option E), MeasurableSet {p : (ℕ → Z) × Ω | dec m p.1 p.2 = x}

namespace DiscProcedure

variable {E Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] (A : DiscProcedure E Z Ω)

open Classical in
/-- The stopping time `M ∈ {0, 1, …} ∪ {∞}`. -/
noncomputable def stopTime (ω : ℕ → Z) (w : Ω) : ℕ∞ :=
  if h : ∃ m, A.dec m ω w ≠ none then (Nat.find h : ℕ∞) else ⊤

open Classical in
/-- The deployed ensemble `ê`. -/
noncomputable def ehat (ω : ℕ → Z) (w : Ω) : E :=
  if h : ∃ m, A.dec m ω w ≠ none then (A.dec (Nat.find h) ω w).getD A.dflt else A.dflt

end DiscProcedure

variable {E Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]

/-- The event `S` lies in `𝓕_m`: it is determined by the first `m` queries and by `w`. -/
def IsFm (m : ℕ) (S : Set ((ℕ → Z) × Ω)) : Prop :=
  ∃ B : Set ((Fin m → Z) × Ω), MeasurableSet B ∧
    S = {p | ((fun k : Fin m => p.1 k), p.2) ∈ B}

/-- The event `S` lies in `𝓕_N` for a random time `N`. -/
def IsFN (N : (ℕ → Z) → Ω → ℕ∞) (S : Set ((ℕ → Z) × Ω)) : Prop :=
  MeasurableSet S ∧ ∀ n : ℕ, IsFm n (S ∩ {p | N p.1 p.2 = n})

namespace DiscMarkovAux

theorem stopTime_eq_coe_iff (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) (m : ℕ) :
    A.stopTime ω w = (m : ℕ∞) ↔ A.dec m ω w ≠ none ∧ ∀ k < m, A.dec k ω w = none := by
  unfold DiscProcedure.stopTime
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    simp only [ne_eq, not_not]
  · simp only [ne_eq, not_exists, not_not] at h
    simp [h m]

theorem stopTime_congr (A : DiscProcedure E Z Ω) {m : ℕ} {ω ω' : ℕ → Z}
    (hω : ∀ t < m, ω t = ω' t) (w : Ω) :
    A.stopTime ω w = (m : ℕ∞) ↔ A.stopTime ω' w = (m : ℕ∞) := by
  rw [stopTime_eq_coe_iff, stopTime_eq_coe_iff, A.adapted m ω ω' w hω]
  have hk : ∀ k < m, A.dec k ω w = A.dec k ω' w :=
    fun k hk => A.adapted k ω ω' w (fun t ht => hω t (by omega))
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hkm => (hk k hkm) ▸ h2 k hkm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hkm => (hk k hkm).symm ▸ h2 k hkm⟩

theorem ehat_of_stopTime (A : DiscProcedure E Z Ω) {ω : ℕ → Z} {w : Ω} {m : ℕ}
    (h : A.stopTime ω w = m) : A.ehat ω w = (A.dec m ω w).getD A.dflt := by
  have h' := (stopTime_eq_coe_iff A ω w m).1 h
  have hex : ∃ k, A.dec k ω w ≠ none := ⟨m, h'.1⟩
  unfold DiscProcedure.ehat
  rw [dif_pos hex]
  have key : ∀ (inst : DecidablePred (fun k => A.dec k ω w ≠ none)),
      @Nat.find _ inst hex = m := by
    intro inst
    rw [Nat.find_eq_iff]
    exact ⟨h'.1, fun k hk => by simpa using h'.2 k hk⟩
  rw [key]

theorem ehat_congr (A : DiscProcedure E Z Ω) {m : ℕ} {ω ω' : ℕ → Z}
    (hω : ∀ t < m, ω t = ω' t) (w : Ω) (h : A.stopTime ω w = m) :
    A.ehat ω w = A.ehat ω' w := by
  rw [ehat_of_stopTime A h, ehat_of_stopTime A ((stopTime_congr A hω w).1 h),
    A.adapted m ω ω' w hω]

theorem measurableSet_stopTime_eq (A : DiscProcedure E Z Ω) (m : ℕ) :
    MeasurableSet {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m} := by
  have : {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m}
      = {p | A.dec m p.1 p.2 = none}ᶜ ∩ ⋂ k ∈ Finset.range m, {p | A.dec k p.1 p.2 = none} := by
    ext p
    simp [stopTime_eq_coe_iff]
  rw [this]
  exact (A.meas m none).compl.inter
    (Finset.measurableSet_biInter _ (fun k _ => A.meas k none))

theorem stopTime_eq_top_or (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) :
    A.stopTime ω w = ⊤ ∨ ∃ m : ℕ, A.stopTime ω w = m := by
  rcases h : A.stopTime ω w with _ | m
  · left; rfl
  · right; exact ⟨m, rfl⟩

theorem stopTime_eq_top_iff (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) :
    A.stopTime ω w = ⊤ ↔ ∀ m, A.dec m ω w = none := by
  unfold DiscProcedure.stopTime
  split_ifs with h
  · simp only [ENat.coe_ne_top, false_iff, not_forall]
    exact h
  · simp only [ne_eq, not_exists, not_not] at h
    simp [h]

theorem ehat_of_top (A : DiscProcedure E Z Ω) {ω : ℕ → Z} {w : Ω} (h : A.stopTime ω w = ⊤) :
    A.ehat ω w = A.dflt := by
  have h' := (stopTime_eq_top_iff A ω w).1 h
  unfold DiscProcedure.ehat
  rw [dif_neg (by simp [h'])]

theorem measurableSet_stopTime_eq' (A : DiscProcedure E Z Ω) (a : ℕ∞) :
    MeasurableSet {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a} := by
  by_cases ha : a = ⊤
  · subst ha
    have : {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = ⊤}
        = (⋃ m : ℕ, {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m})ᶜ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro h m hm
        rw [h] at hm
        exact ENat.coe_ne_top m hm.symm
      · intro h
        rcases stopTime_eq_top_or A p.1 p.2 with h' | ⟨m, hm⟩
        · exact h'
        · exact absurd hm (h m)
    rw [this]
    exact (MeasurableSet.iUnion (fun m => measurableSet_stopTime_eq A m)).compl
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    exact measurableSet_stopTime_eq A m

theorem measurableSet_ehat_eq [Countable E] (A : DiscProcedure E Z Ω) (e : E) :
    MeasurableSet {p : (ℕ → Z) × Ω | A.ehat p.1 p.2 = e} := by
  have : {p : (ℕ → Z) × Ω | A.ehat p.1 p.2 = e}
      = (⋃ m : ℕ, ({p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m} ∩
          ⋃ x ∈ {x : Option E | x.getD A.dflt = e}, {p : (ℕ → Z) × Ω | A.dec m p.1 p.2 = x}))
        ∪ ({p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = ⊤} ∩ {_p | A.dflt = e}) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    rcases stopTime_eq_top_or A p.1 p.2 with h | ⟨m, h⟩
    · rw [ehat_of_top A h]
      constructor
      · intro hd
        exact Or.inr ⟨h, hd⟩
      · rintro (⟨m, hm, _⟩ | ⟨_, hd⟩)
        · rw [h] at hm
          exact absurd hm.symm (ENat.coe_ne_top m)
        · exact hd
    · rw [ehat_of_stopTime A h]
      constructor
      · intro hd
        exact Or.inl ⟨m, h, A.dec m p.1 p.2, hd, rfl⟩
      · rintro (⟨m', hm', x, hx, hdx⟩ | ⟨ht, _⟩)
        · have hmm : m' = m := by
            rw [h] at hm'
            exact_mod_cast hm'.symm
          subst hmm
          rw [hdx]
          exact hx
        · rw [h] at ht
          exact absurd ht (ENat.coe_ne_top m)
  rw [this]
  refine MeasurableSet.union (MeasurableSet.iUnion (fun m =>
    (measurableSet_stopTime_eq A m).inter
      (MeasurableSet.biUnion (Set.to_countable _) (fun x _ => A.meas m x)))) ?_
  exact (measurableSet_stopTime_eq' A ⊤).inter (MeasurableSet.const _)

theorem measurableSet_stop_ehat_eq [Countable E] (A : DiscProcedure E Z Ω) (x : ℕ∞ × E) :
    MeasurableSet {p : (ℕ → Z) × Ω | (A.stopTime p.1 p.2, A.ehat p.1 p.2) = x} := by
  have : {p : (ℕ → Z) × Ω | (A.stopTime p.1 p.2, A.ehat p.1 p.2) = x}
      = {p | A.stopTime p.1 p.2 = x.1} ∩ {p | A.ehat p.1 p.2 = x.2} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Prod.ext_iff]
  rw [this]
  exact (measurableSet_stopTime_eq' A x.1).inter (measurableSet_ehat_eq A x.2)

theorem measurable_sJoin_const (n : ℕ) (ω₀ : ℕ → Z) :
    Measurable (fun q : (Fin n → Z) × Ω => (sJoin n q.1 ω₀, q.2)) :=
  ((measurable_sJoin n).comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd

/-- The ensemble deployed at time `m`, read off the first `n` queries and the randomization. -/
noncomputable def epsAt (A : DiscProcedure E Z Ω) (ω₀ : ℕ → Z) (n m : ℕ)
    (q : (Fin n → Z) × Ω) : E :=
  (A.dec m (sJoin n q.1 ω₀) q.2).getD A.dflt

theorem measurableSet_epsAt_eq [Countable E] (A : DiscProcedure E Z Ω) (ω₀ : ℕ → Z)
    (n m : ℕ) (e : E) : MeasurableSet {q : (Fin n → Z) × Ω | epsAt A ω₀ n m q = e} := by
  have hmeas := measurable_sJoin_const (Ω := Ω) n ω₀
  have : {q : (Fin n → Z) × Ω | epsAt A ω₀ n m q = e}
      = ⋃ x ∈ {x : Option E | x.getD A.dflt = e},
          (fun q : (Fin n → Z) × Ω => (sJoin n q.1 ω₀, q.2)) ⁻¹'
            {p : (ℕ → Z) × Ω | A.dec m p.1 p.2 = x} := by
    ext q
    simp only [epsAt, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨x, hx, hdx⟩
      rw [hdx]
      exact hx
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun x _ => hmeas (A.meas m x))

omit [MeasurableSpace Z] in
theorem sJoin_sRestr_agree (ω₀ : ℕ → Z) {n m : ℕ} (hmn : m ≤ n) (ω : ℕ → Z) :
    ∀ t < m, ω t = sJoin n (sRestr n ω) ω₀ t := by
  intro t ht
  simp [sJoin, sRestr, show t < n by omega]

theorem ehat_eq_epsAt (A : DiscProcedure E Z Ω) (ω₀ : ℕ → Z) {n m : ℕ} (hmn : m ≤ n)
    {ω : ℕ → Z} {w : Ω} (h : A.stopTime ω w = m) :
    A.ehat ω w = epsAt A ω₀ n m (sRestr n ω, w) := by
  rw [ehat_of_stopTime A h, epsAt]
  congr 1
  exact A.adapted m ω _ w (sJoin_sRestr_agree ω₀ hmn ω)

theorem stopTime_eq_iff_sJoin (A : DiscProcedure E Z Ω) (ω₀ : ℕ → Z) {n m : ℕ} (hmn : m ≤ n)
    (ω : ℕ → Z) (w : Ω) :
    A.stopTime ω w = m ↔ A.stopTime (sJoin n (sRestr n ω) ω₀) w = m :=
  stopTime_congr A (sJoin_sRestr_agree ω₀ hmn ω) w

end DiscMarkovAux

namespace DiscPopulation

variable (P : DiscPopulation E Z)

/-- The realized discounted cost `C_γ = Σ_{t < M} γ^t c^all_t + Σ_{t ≥ M} γ^t c_{ê t}`. -/
noncomputable def Cgam (γ : ℝ) (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    (if (t : ℕ∞) < A.stopTime ω w then P.gcall (ω t) else P.gc (A.ehat ω w) (ω t))

/-- `J_γ(M, ê) = Σ_{t < M} γ^t c^all_t + γ^M H c(ê)`. -/
noncomputable def Jgam (γ : ℝ) (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) : ℝ :=
  (∑' t : ℕ, if (t : ℕ∞) < A.stopTime ω w then γ ^ t * P.gcall (ω t) else 0)
    + if A.stopTime ω w = ⊤ then 0
      else γ ^ (A.stopTime ω w).toNat * (1 / (1 - γ)) * P.cμ (A.ehat ω w)

/-- The agreement indicator `ã_t` of a decision: `1` on the explored queries and `a_{ê t}` after. -/
noncomputable def atil (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) (t : ℕ) : ℝ :=
  if (t : ℕ∞) < A.stopTime ω w then 1 else P.ga (A.ehat ω w) (ω t)

/-- The realized discounted agreement `A_γ = (1-γ) Σ_{k ≥ 0} γ^k a_{ê, M+k}` after the commitment. -/
noncomputable def Agam (γ : ℝ) (A : DiscProcedure E Z Ω) (ω : ℕ → Z) (w : Ω) : ℝ :=
  (1 - γ) * ∑' k : ℕ, γ ^ k * P.ga (A.ehat ω w) (ω ((A.stopTime ω w).toNat + k))

private theorem stream_isProb [IsProbabilityMeasure P.law] : IsProbabilityMeasure P.stream := by
  unfold stream
  infer_instance

private theorem Cgam_eq_Jgam_of_top (γ : ℝ) (A : DiscProcedure E Z Ω) {ω : ℕ → Z} {w : Ω}
    (h : A.stopTime ω w = ⊤) : P.Cgam γ A ω w = P.Jgam γ A ω w := by
  unfold Cgam Jgam
  simp only [h, ENat.coe_lt_top, if_true, add_zero]

private theorem Cgam_sub_Jgam {cmax : ℝ} (hP : P.Valid cmax) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (A : DiscProcedure E Z Ω) {ω : ℕ → Z} {w : Ω} {m : ℕ}
    (h : A.stopTime ω w = m) :
    P.Cgam γ A ω w - P.Jgam γ A ω w
      = γ ^ m * ((∑' k, γ ^ k * P.gc (A.ehat ω w) (ω (m + k)))
          - 1 / (1 - γ) * P.cμ (A.ehat ω w)) := by
  unfold Cgam Jgam
  simp only [h, Nat.cast_lt, ENat.coe_ne_top, ENat.toNat_coe, ↓reduceIte]
  set e := A.ehat ω w
  have hb : ∀ t, |(if t < m then P.gcall (ω t) else P.gc e (ω t))| ≤ cmax := by
    intro t
    have h1 := hP.c_nonneg e (ω t)
    have h2 := hP.c_le_call e (ω t)
    have h3 := hP.call_le (ω t)
    split_ifs
    · rw [abs_of_nonneg (by linarith)]
      exact h3
    · rw [abs_of_nonneg h1]
      linarith
  have hF := DiscMarkovAux.summable_disc hγ0 hγ1 hb
  have hG : Summable (fun t => if t < m then γ ^ t * P.gcall (ω t) else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range m)
    intro t ht
    simp only [Finset.mem_range] at ht
    simp [ht]
  have hFG := hF.sub hG
  rw [show ∀ a b c : ℝ, a - (b + c) = (a - b) - c from fun a b c => by ring, ← hF.tsum_sub hG,
    ← hFG.sum_add_tsum_nat_add m]
  have hfin : ∑ t ∈ Finset.range m,
      (γ ^ t * (if t < m then P.gcall (ω t) else P.gc e (ω t))
        - (if t < m then γ ^ t * P.gcall (ω t) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun t ht => ?_)
    simp only [Finset.mem_range] at ht
    simp [ht]
  rw [hfin, zero_add]
  have htail : ∀ k, (γ ^ (k + m) * (if k + m < m then P.gcall (ω (k + m))
        else P.gc e (ω (k + m)))
      - (if k + m < m then γ ^ (k + m) * P.gcall (ω (k + m)) else 0))
      = γ ^ m * (γ ^ k * P.gc e (ω (m + k))) := by
    intro k
    have : ¬ (k + m < m) := by omega
    simp only [this, if_false, sub_zero]
    rw [pow_add, add_comm k m]
    ring
  rw [tsum_congr htail, tsum_mul_left]
  ring

/-- For a fixed ensemble, the realized discounted cost deviates from `H c(e)` by more than
`c_max √(½ H log(2/δ'))` with probability at most `δ'`. -/
private theorem bad_fixed [IsProbabilityMeasure P.law] {cmax : ℝ} (hP : P.Valid cmax) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (e : E) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    P.stream.real {ω | cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ'))
      < |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|} ≤ δ' := by
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure P.law
  have hcmax : 0 ≤ cmax := (hP.c_nonneg e z0).trans ((hP.c_le_call e z0).trans (hP.call_le z0))
  have hfb : ∀ z, 0 ≤ P.gc e z ∧ P.gc e z ≤ cmax :=
    fun z => ⟨hP.c_nonneg e z, (hP.c_le_call e z).trans (hP.call_le z)⟩
  rcases hcmax.eq_or_lt with h0 | hpos
  · have hzero : ∀ z, P.gc e z = 0 := fun z => le_antisymm (h0 ▸ (hfb z).2) (hfb z).1
    have hc0 : P.cμ e = 0 := by simp [cμ, hzero]
    have : {ω : ℕ → Z | cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ'))
        < |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|} = ∅ := by
      ext ω
      simp [hzero, hc0, ← h0]
    rw [this, measureReal_empty]
    exact hδ0.le
  · have h1g : 0 < 1 - γ := by linarith
    have hlog : 0 < Real.log (2 / δ') := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
    set s := cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ')) with hs_def
    have hs : 0 < s := mul_pos hpos (Real.sqrt_pos.mpr (by positivity))
    have hh := DiscMarkovAux.hoeffding_disc_abs P.law (hP.meas_c e) hpos hfb hγ0 hγ1 hs
    have hs2 : s ^ 2 = cmax ^ 2 * (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ')) := by
      rw [hs_def, mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : -2 * s ^ 2 * (1 - γ ^ 2) / cmax ^ 2 ≤ -Real.log (2 / δ') := by
      rw [hs2]
      have : -2 * (cmax ^ 2 * (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ'))) * (1 - γ ^ 2)
          / cmax ^ 2 = -(1 + γ) * Real.log (2 / δ') := by
        field_simp
        ring
      rw [this]
      nlinarith
    calc P.stream.real {ω | s < |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|}
        ≤ 2 * Real.exp (-2 * s ^ 2 * (1 - γ ^ 2) / cmax ^ 2) := hh
      _ ≤ 2 * Real.exp (-Real.log (2 / δ')) := by gcongr
      _ = δ' := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

variable [IsProbabilityMeasure P.law] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- **Lemma B.1(a)**, first claim: conditional on `𝓕_M` and on `{M = m}`, the queries after `M`
are i.i.d. with law `P.law` (for every event of `𝓕_M`). -/
theorem lemmaB1_markov (A : DiscProcedure E Z Ω) {S : Set ((ℕ → Z) × Ω)}
    (hS : IsFN A.stopTime S) (m : ℕ) {B : Set (ℕ → Z)} (hB : MeasurableSet B) :
    (P.stream.prod ν) (S ∩ {p | A.stopTime p.1 p.2 = m} ∩ {p | (fun t => p.1 (m + t)) ∈ B})
      = (P.stream.prod ν) (S ∩ {p | A.stopTime p.1 p.2 = m}) * P.stream B := by
  obtain ⟨B', hB', hSB⟩ := hS.2 m
  rw [hSB]
  have hK0 : MeasurableSet {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B'} :=
    (((DiscMarkovAux.measurable_sRestr m).comp measurable_fst).prodMk measurable_snd) hB'
  have hK1 : MeasurableSet {p : (ℕ → Z) × Ω | (fun t => p.1 (m + t)) ∈ B} :=
    ((DiscMarkovAux.measurable_sShift m).comp measurable_fst) hB
  have hfin : P.stream B ≠ ⊤ := by
    haveI := stream_isProb P
    exact measure_ne_top _ _
  unfold stream at hfin ⊢
  rw [DiscMarkovAux.measure_prod_split P.law ν m (hK0.inter hK1),
    DiscMarkovAux.measure_prod_split P.law ν m hK0, ← lintegral_mul_const' _ _ hfin]
  refine lintegral_congr (fun w => ?_)
  rw [← lintegral_mul_const' _ _ hfin]
  refine lintegral_congr (fun y => ?_)
  by_cases hyw : (y, w) ∈ B'
  · have e1 : {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈
        {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B'}
          ∩ {p | (fun t => p.1 (m + t)) ∈ B}} = B := by
      ext ω'
      simp [hyw]
    have e2 : {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈
        {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B'}} = Set.univ := by
      ext ω'
      simp [hyw]
    rw [e1, e2, measure_univ, one_mul]
  · have e1 : {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈
        {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B'}
          ∩ {p | (fun t => p.1 (m + t)) ∈ B}} = ∅ := by
      ext ω'
      simp [hyw]
    have e2 : {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈
        {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B'}} = ∅ := by
      ext ω'
      simp [hyw]
    rw [e1, e2, measure_empty, zero_mul]

/-! ### Lemma B.1(a) and Proposition B.2(a) for countably many ensembles

With countably many ensembles the deployed ensemble, the realized discounted cost and the realized
discounted agreement are measurable, and the claims follow from the Markov property of the stream
at each fixed value of the stopping time. -/

private theorem lemmaB1_a_of_countable [Countable E] {cmax : ℝ} (hP : P.Valid cmax)
    (A : DiscProcedure E Z Ω) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {S : Set ((ℕ → Z) × Ω)}
    (hS : IsFN A.stopTime S) :
    ∫ p in S, P.Cgam γ A p.1 p.2 ∂(P.stream.prod ν)
      = ∫ p in S, P.Jgam γ A p.1 p.2 ∂(P.stream.prod ν) := by
  classical
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure P.law
  haveI := stream_isProb P
  have hcmax : 0 ≤ cmax :=
    (hP.c_nonneg P.triv z0).trans ((hP.c_le_call _ _).trans (hP.call_le _))
  have h1g : 0 < 1 - γ := by linarith
  have hH : 0 < 1 / (1 - γ) := div_pos one_pos h1g
  have hcμ : ∀ e, 0 ≤ P.cμ e ∧ P.cμ e ≤ cmax := fun e =>
    DiscMarkovAux.integral_mem_Icc P.law (hP.meas_c e)
      (fun z => ⟨hP.c_nonneg e z, (hP.c_le_call e z).trans (hP.call_le z)⟩)
  have hgc : ∀ e z, |P.gc e z| ≤ cmax := fun e z => by
    rw [abs_of_nonneg (hP.c_nonneg e z)]
    exact (hP.c_le_call e z).trans (hP.call_le z)
  have hgcall : ∀ z, |P.gcall z| ≤ cmax := fun z => by
    rw [abs_of_nonneg ((hP.c_nonneg P.triv z).trans (hP.c_le_call _ _))]
    exact hP.call_le z
  have hκ := DiscMarkovAux.measurableSet_stop_ehat_eq A
  have hbC : ∀ (a : ℕ∞) (e : E) (p : (ℕ → Z) × Ω) (t : ℕ),
      |(if (t : ℕ∞) < a then P.gcall (p.1 t) else P.gc e (p.1 t))| ≤ cmax := by
    intro a e p t
    split_ifs
    · exact hgcall _
    · exact hgc _ _
  have hbJ : ∀ (a : ℕ∞) (p : (ℕ → Z) × Ω) (t : ℕ),
      |(if (t : ℕ∞) < a then P.gcall (p.1 t) else 0)| ≤ cmax := by
    intro a p t
    split_ifs
    · exact hgcall _
    · rw [abs_zero]
      exact hcmax
  have hJsum : ∀ (a : ℕ∞) (p : (ℕ → Z) × Ω),
      (∑' t : ℕ, if (t : ℕ∞) < a then γ ^ t * P.gcall (p.1 t) else 0)
        = ∑' t : ℕ, γ ^ t * (if (t : ℕ∞) < a then P.gcall (p.1 t) else 0) := by
    intro a p
    exact tsum_congr (fun t => by split_ifs <;> simp)
  have hmC : Measurable (fun p : (ℕ → Z) × Ω => P.Cgam γ A p.1 p.2) := by
    refine DiscMarkovAux.measurable_of_countable_index
      (κ := fun p : (ℕ → Z) × Ω => (A.stopTime p.1 p.2, A.ehat p.1 p.2)) hκ
      (F := fun x p => ∑' t : ℕ, γ ^ t *
        (if (t : ℕ∞) < x.1 then P.gcall (p.1 t) else P.gc x.2 (p.1 t))) (fun x => ?_)
    refine DiscMarkovAux.measurable_tsum_of_summable (fun t => ?_)
      (fun p => DiscMarkovAux.summable_disc hγ0 hγ1 (hbC x.1 x.2 p))
    refine Measurable.const_mul ?_ _
    by_cases ht : (t : ℕ∞) < x.1
    · simp only [ht, if_true]
      exact hP.meas_call.comp ((measurable_pi_apply t).comp measurable_fst)
    · simp only [ht, if_false]
      exact (hP.meas_c x.2).comp ((measurable_pi_apply t).comp measurable_fst)
  have hmJ : Measurable (fun p : (ℕ → Z) × Ω => P.Jgam γ A p.1 p.2) := by
    refine DiscMarkovAux.measurable_of_countable_index
      (κ := fun p : (ℕ → Z) × Ω => (A.stopTime p.1 p.2, A.ehat p.1 p.2)) hκ
      (F := fun x p => (∑' t : ℕ, if (t : ℕ∞) < x.1 then γ ^ t * P.gcall (p.1 t) else 0)
        + if x.1 = ⊤ then 0 else γ ^ x.1.toNat * (1 / (1 - γ)) * P.cμ x.2) (fun x => ?_)
    refine Measurable.add ?_ measurable_const
    simp_rw [hJsum x.1]
    refine DiscMarkovAux.measurable_tsum_of_summable (fun t => ?_)
      (fun p => DiscMarkovAux.summable_disc hγ0 hγ1 (hbJ x.1 p))
    refine Measurable.const_mul ?_ _
    by_cases ht : (t : ℕ∞) < x.1
    · simp only [ht, if_true]
      exact hP.meas_call.comp ((measurable_pi_apply t).comp measurable_fst)
    · simp only [ht, if_false]
      exact measurable_const
  have hCb : ∀ p : (ℕ → Z) × Ω, |P.Cgam γ A p.1 p.2| ≤ cmax / (1 - γ) := fun p =>
    DiscMarkovAux.abs_tsum_disc_le hγ0 hγ1 (hbC (A.stopTime p.1 p.2) (A.ehat p.1 p.2) p)
  have hJb : ∀ p : (ℕ → Z) × Ω, |P.Jgam γ A p.1 p.2| ≤ 2 * (cmax / (1 - γ)) := by
    intro p
    have h1 : |∑' t : ℕ, if (t : ℕ∞) < A.stopTime p.1 p.2 then γ ^ t * P.gcall (p.1 t) else 0|
        ≤ cmax / (1 - γ) := by
      rw [hJsum]
      exact DiscMarkovAux.abs_tsum_disc_le hγ0 hγ1 (hbJ (A.stopTime p.1 p.2) p)
    have h2 : |(if A.stopTime p.1 p.2 = ⊤ then (0 : ℝ)
        else γ ^ (A.stopTime p.1 p.2).toNat * (1 / (1 - γ)) * P.cμ (A.ehat p.1 p.2))|
        ≤ cmax / (1 - γ) := by
      split_ifs
      · rw [abs_zero]
        exact div_nonneg hcmax h1g.le
      · have hc := hcμ (A.ehat p.1 p.2)
        have hp1 : γ ^ (A.stopTime p.1 p.2).toNat ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
        have hp0 : 0 < γ ^ (A.stopTime p.1 p.2).toNat := pow_pos hγ0 _
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp0.le hH.le) hc.1)]
        calc γ ^ (A.stopTime p.1 p.2).toNat * (1 / (1 - γ)) * P.cμ (A.ehat p.1 p.2)
            ≤ γ ^ (A.stopTime p.1 p.2).toNat * (1 / (1 - γ)) * cmax :=
              mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hp0.le hH.le)
          _ ≤ 1 * (1 / (1 - γ)) * cmax :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp1 hH.le) hcmax
          _ = cmax / (1 - γ) := by ring
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    obtain ⟨b1, b2⟩ := abs_le.mp h2
    unfold Jgam
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hintC : Integrable (fun p : (ℕ → Z) × Ω => P.Cgam γ A p.1 p.2) (P.stream.prod ν) :=
    Integrable.of_mem_Icc (-(cmax / (1 - γ))) (cmax / (1 - γ)) hmC.aemeasurable
      (ae_of_all _ (fun p => ⟨(abs_le.mp (hCb p)).1, (abs_le.mp (hCb p)).2⟩))
  have hintJ : Integrable (fun p : (ℕ → Z) × Ω => P.Jgam γ A p.1 p.2) (P.stream.prod ν) :=
    Integrable.of_mem_Icc (-(2 * (cmax / (1 - γ)))) (2 * (cmax / (1 - γ))) hmJ.aemeasurable
      (ae_of_all _ (fun p => ⟨(abs_le.mp (hJb p)).1, (abs_le.mp (hJb p)).2⟩))
  -- decomposition by the value of the stopping time
  rw [← sub_eq_zero, ← integral_sub hintC.integrableOn hintJ.integrableOn]
  have hSU : (⋃ a : ℕ∞, S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) = S := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨_, hp, rfl⟩⟩
  have hmS : ∀ a : ℕ∞, MeasurableSet (S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) :=
    fun a => hS.1.inter (DiscMarkovAux.measurableSet_stopTime_eq' A a)
  have hdisj : Pairwise (Function.onFun Disjoint
      fun a : ℕ∞ => S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) := by
    intro a b hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro p ⟨_, hpa⟩ ⟨_, hpb⟩
    exact hab (hpa.symm.trans hpb)
  have hint : IntegrableOn (fun p : (ℕ → Z) × Ω => P.Cgam γ A p.1 p.2 - P.Jgam γ A p.1 p.2)
      (⋃ a : ℕ∞, S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) (P.stream.prod ν) := by
    rw [hSU]
    exact (hintC.sub hintJ).integrableOn
  rw [← hSU, integral_iUnion hmS hdisj hint]
  refine (tsum_congr (fun a => ?_)).trans tsum_zero
  by_cases ha : a = ⊤
  · subst ha
    refine setIntegral_eq_zero_of_forall_eq_zero (fun p hp => ?_)
    show P.Cgam γ A p.1 p.2 - P.Jgam γ A p.1 p.2 = 0
    rw [Cgam_eq_Jgam_of_top P γ A hp.2, sub_self]
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    obtain ⟨B, hB, hSB⟩ := hS.2 m
    rw [hSB]
    set ω₀ : ℕ → Z := fun _ => z0 with hω₀
    set ε := DiscMarkovAux.epsAt A ω₀ m m with hε
    have hεm : ∀ e, MeasurableSet {q : (Fin m → Z) × Ω | ε q = e} :=
      DiscMarkovAux.measurableSet_epsAt_eq A ω₀ m m
    set G : ((Fin m → Z) × Ω) × (ℕ → Z) → ℝ := fun x => if x.1 ∈ B then
      γ ^ m * ((∑' k, γ ^ k * P.gc (ε x.1) (x.2 k)) - 1 / (1 - γ) * P.cμ (ε x.1)) else 0
      with hG
    have hGm : Measurable G := by
      refine DiscMarkovAux.measurable_of_countable_index
        (κ := fun x : ((Fin m → Z) × Ω) × (ℕ → Z) => ε x.1)
        (fun e => measurable_fst (hεm e))
        (F := fun e x => if x.1 ∈ B then
          γ ^ m * ((∑' k, γ ^ k * P.gc e (x.2 k)) - 1 / (1 - γ) * P.cμ e) else 0) (fun e => ?_)
      refine Measurable.ite (measurable_fst hB) ?_ measurable_const
      refine ((DiscMarkovAux.measurable_tsum_of_summable (fun k => ?_) (fun x : ((Fin m → Z) × Ω) × (ℕ → Z) =>
        DiscMarkovAux.summable_disc hγ0 hγ1 (fun k => hgc e (x.2 k)))).sub
          measurable_const).const_mul _
      exact ((hP.meas_c e).comp ((measurable_pi_apply k).comp measurable_snd)).const_mul _
    have hGb : ∀ x, |G x| ≤ 2 * (cmax / (1 - γ)) := by
      intro x
      simp only [hG]
      split_ifs
      · have h1 := DiscMarkovAux.abs_tsum_disc_le hγ0 hγ1 (fun k => hgc (ε x.1) (x.2 k))
        have h2 := hcμ (ε x.1)
        have hp1 : γ ^ m ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
        have hp0 : 0 < γ ^ m := pow_pos hγ0 m
        have h4 : 1 / (1 - γ) * P.cμ (ε x.1) ≤ cmax / (1 - γ) := by
          calc 1 / (1 - γ) * P.cμ (ε x.1) ≤ 1 / (1 - γ) * cmax :=
                mul_le_mul_of_nonneg_left h2.2 hH.le
            _ = cmax / (1 - γ) := by ring
        have h5 : 0 ≤ 1 / (1 - γ) * P.cμ (ε x.1) := mul_nonneg hH.le h2.1
        obtain ⟨a1, a2⟩ := abs_le.mp h1
        have h3 : |(∑' k, γ ^ k * P.gc (ε x.1) (x.2 k)) - 1 / (1 - γ) * P.cμ (ε x.1)|
            ≤ 2 * (cmax / (1 - γ)) := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos hp0]
        calc γ ^ m * |(∑' k, γ ^ k * P.gc (ε x.1) (x.2 k)) - 1 / (1 - γ) * P.cμ (ε x.1)|
            ≤ 1 * (2 * (cmax / (1 - γ))) := mul_le_mul hp1 h3 (abs_nonneg _) zero_le_one
          _ = 2 * (cmax / (1 - γ)) := one_mul _
      · rw [abs_zero]
        exact mul_nonneg zero_le_two (div_nonneg hcmax h1g.le)
    have hG0 : ∀ x : ((Fin m → Z) × Ω) × (ℕ → Z), x.1 ∉ B → G x = 0 := fun x hx => by
      simp only [hG, if_neg hx]
    have hfG : ∀ p : (ℕ → Z) × Ω, (DiscMarkovAux.sRestr m p.1, p.2) ∈ B →
        P.Cgam γ A p.1 p.2 - P.Jgam γ A p.1 p.2 = G (DiscMarkovAux.sPhi m p) := by
      intro p hp
      have hpS : p ∈ S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m} := by
        rw [hSB]
        exact hp
      have hM : A.stopTime p.1 p.2 = m := hpS.2
      rw [Cgam_sub_Jgam P hP hγ0 hγ1 A hM, DiscMarkovAux.ehat_eq_epsAt A ω₀ le_rfl hM]
      simp only [hG, DiscMarkovAux.sPhi]
      rw [if_pos hp]
      rfl
    calc ∫ p in {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B},
          P.Cgam γ A p.1 p.2 - P.Jgam γ A p.1 p.2 ∂(P.stream.prod ν)
        = ∫ q, ∫ ω', G (q, ω') ∂(Measure.infinitePi fun _ : ℕ => P.law)
            ∂((Measure.pi fun _ : Fin m => P.law).prod ν) :=
          DiscMarkovAux.setIntegral_markov P.law ν m hB hGm hGb hG0 hfG
      _ = ∫ _q, (0 : ℝ) ∂((Measure.pi fun _ : Fin m => P.law).prod ν) := by
          refine integral_congr_ae (ae_of_all _ (fun q => ?_))
          by_cases hq : q ∈ B
          · have hI : ∀ ω' : ℕ → Z, G (q, ω') = γ ^ m * ((∑' k, γ ^ k * P.gc (ε q) (ω' k))
                - 1 / (1 - γ) * P.cμ (ε q)) := fun ω' => by
              simp only [hG]
              exact if_pos hq
            simp only [hI]
            have hmk : ∀ k, Measurable (fun ω' : ℕ → Z => P.gc (ε q) (ω' k)) :=
              fun k => (hP.meas_c (ε q)).comp (measurable_pi_apply k)
            rw [integral_const_mul, integral_sub
              (DiscMarkovAux.integrable_tsum_disc _ hγ0 hγ1 hmk (fun k ω' => hgc _ _))
              (integrable_const _), integral_const, probReal_univ, one_smul,
              DiscMarkovAux.integral_tsum_disc _ hγ0 hγ1 hmk (fun k ω' => hgc _ _)]
            simp_rw [DiscMarkovAux.integral_coord P.law (hP.meas_c (ε q))]
            rw [DiscMarkovAux.tsum_disc_const hγ0 hγ1]
            simp only [cμ]
            ring
          · have hI : ∀ ω' : ℕ → Z, G (q, ω') = 0 := fun ω' => hG0 (q, ω') hq
            simp only [hI, integral_zero]
      _ = 0 := by simp

private theorem propB2_a_formula_of_countable [Countable E] (hmeas : ∀ e, Measurable (P.ga e))
    (hbin : ∀ e z, P.ga e z = 0 ∨ P.ga e z = 1) (A : DiscProcedure E Z Ω) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : ℕ) {S : Set ((ℕ → Z) × Ω)}
    (hS : IsFN (fun ω w => max (s : ℕ∞) (A.stopTime ω w)) S)
    (hfin : S ⊆ {p | A.stopTime p.1 p.2 < ⊤}) :
    ∫ p in S, (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k) ∂(P.stream.prod ν)
      = ∫ p in S, (1 - γ ^ ((A.stopTime p.1 p.2).toNat - s) * (1 - P.aμ (A.ehat p.1 p.2)))
          ∂(P.stream.prod ν) := by
  classical
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure P.law
  haveI := stream_isProb P
  have h1g : 0 < 1 - γ := by linarith
  have hga : ∀ e z, 0 ≤ P.ga e z ∧ P.ga e z ≤ 1 := fun e z => by
    rcases hbin e z with h | h <;> rw [h] <;> norm_num
  have haμ : ∀ e, 0 ≤ P.aμ e ∧ P.aμ e ≤ 1 := fun e =>
    DiscMarkovAux.integral_mem_Icc P.law (hmeas e) (hga e)
  have hκ := DiscMarkovAux.measurableSet_stop_ehat_eq A
  have hbL : ∀ (a : ℕ∞) (e : E) (p : (ℕ → Z) × Ω) (k : ℕ),
      |(if ((s + k : ℕ) : ℕ∞) < a then (1 : ℝ) else P.ga e (p.1 (s + k)))| ≤ 1 := by
    intro a e p k
    split_ifs
    · rw [abs_one]
    · rw [abs_of_nonneg (hga _ _).1]
      exact (hga _ _).2
  have hmL : Measurable (fun p : (ℕ → Z) × Ω =>
      (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k)) := by
    refine DiscMarkovAux.measurable_of_countable_index
      (κ := fun p : (ℕ → Z) × Ω => (A.stopTime p.1 p.2, A.ehat p.1 p.2)) hκ
      (F := fun x p => (1 - γ) * ∑' k : ℕ, γ ^ k *
        (if ((s + k : ℕ) : ℕ∞) < x.1 then (1 : ℝ) else P.ga x.2 (p.1 (s + k)))) (fun x => ?_)
    refine Measurable.const_mul (DiscMarkovAux.measurable_tsum_of_summable (fun k => ?_)
      (fun p => DiscMarkovAux.summable_disc hγ0 hγ1 (hbL x.1 x.2 p))) _
    refine Measurable.const_mul ?_ _
    by_cases hk : ((s + k : ℕ) : ℕ∞) < x.1
    · simp only [hk, if_true]
      exact measurable_const
    · simp only [hk, if_false]
      exact (hmeas x.2).comp ((measurable_pi_apply _).comp measurable_fst)
  have hmR : Measurable (fun p : (ℕ → Z) × Ω =>
      1 - γ ^ ((A.stopTime p.1 p.2).toNat - s) * (1 - P.aμ (A.ehat p.1 p.2))) :=
    DiscMarkovAux.measurable_of_countable_index
      (κ := fun p : (ℕ → Z) × Ω => (A.stopTime p.1 p.2, A.ehat p.1 p.2)) hκ
      (F := fun x _ => 1 - γ ^ (x.1.toNat - s) * (1 - P.aμ x.2)) (fun x => measurable_const)
  have hintL : Integrable (fun p : (ℕ → Z) × Ω =>
      (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k)) (P.stream.prod ν) := by
    refine Integrable.of_mem_Icc (-1) 1 hmL.aemeasurable (ae_of_all _ (fun p => ?_))
    have h := DiscMarkovAux.abs_tsum_disc_le hγ0 hγ1
      (hbL (A.stopTime p.1 p.2) (A.ehat p.1 p.2) p)
    have h' : |(1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k)| ≤ 1 := by
      rw [abs_mul, abs_of_pos h1g]
      calc (1 - γ) * |∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k)|
          ≤ (1 - γ) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left h h1g.le
        _ = 1 := by field_simp
    exact ⟨(abs_le.mp h').1, (abs_le.mp h').2⟩
  have hintR : Integrable (fun p : (ℕ → Z) × Ω =>
      1 - γ ^ ((A.stopTime p.1 p.2).toNat - s) * (1 - P.aμ (A.ehat p.1 p.2)))
      (P.stream.prod ν) := by
    refine Integrable.of_mem_Icc 0 1 hmR.aemeasurable (ae_of_all _ (fun p => ?_))
    have h1 := haμ (A.ehat p.1 p.2)
    have hp1 : γ ^ ((A.stopTime p.1 p.2).toNat - s) ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have hp0 : 0 < γ ^ ((A.stopTime p.1 p.2).toNat - s) := pow_pos hγ0 _
    constructor <;> nlinarith [h1.1, h1.2]
  -- decomposition by the value of the stopping time
  have hSU : (⋃ a : ℕ∞, S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) = S := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨_, hp, rfl⟩⟩
  have hmS : ∀ a : ℕ∞, MeasurableSet (S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) :=
    fun a => hS.1.inter (DiscMarkovAux.measurableSet_stopTime_eq' A a)
  have hdisj : Pairwise (Function.onFun Disjoint
      fun a : ℕ∞ => S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) := by
    intro a b hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro p ⟨_, hpa⟩ ⟨_, hpb⟩
    exact hab (hpa.symm.trans hpb)
  have hIL : IntegrableOn (fun p : (ℕ → Z) × Ω =>
      (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k))
      (⋃ a : ℕ∞, S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) (P.stream.prod ν) := by
    rw [hSU]
    exact hintL.integrableOn
  have hIR : IntegrableOn (fun p : (ℕ → Z) × Ω =>
      1 - γ ^ ((A.stopTime p.1 p.2).toNat - s) * (1 - P.aμ (A.ehat p.1 p.2)))
      (⋃ a : ℕ∞, S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = a}) (P.stream.prod ν) := by
    rw [hSU]
    exact hintR.integrableOn
  rw [← hSU, integral_iUnion hmS hdisj hIL, integral_iUnion hmS hdisj hIR]
  refine tsum_congr (fun a => ?_)
  by_cases ha : a = ⊤
  · subst ha
    have hempty : S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = ⊤} = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hp hM
      have h := hfin hp
      simp only [Set.mem_setOf_eq, hM, lt_self_iff_false] at h
    rw [hempty, Measure.restrict_empty, integral_zero_measure, integral_zero_measure]
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    set n := max s m with hn
    have hmn : m ≤ n := le_max_right s m
    obtain ⟨Bn, hBn, hSBn⟩ := hS.2 n
    set ω₀ : ℕ → Z := fun _ => z0 with hω₀
    set Bm : Set ((Fin n → Z) × Ω) :=
      {q | A.stopTime (DiscMarkovAux.sJoin n q.1 ω₀) q.2 = m} with hBm_def
    have hBm : MeasurableSet Bm :=
      (DiscMarkovAux.measurable_sJoin_const (Ω := Ω) n ω₀)
        (DiscMarkovAux.measurableSet_stopTime_eq A m)
    have hB : MeasurableSet (Bn ∩ Bm) := hBn.inter hBm
    have hmax : max (s : ℕ∞) (m : ℕ∞) = (n : ℕ∞) := by
      rcases le_total s m with h | h
      · rw [hn, max_eq_right h, max_eq_right (by exact_mod_cast h)]
      · rw [hn, max_eq_left h, max_eq_left (by exact_mod_cast h)]
    have hSm : S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m}
        = {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ Bn ∩ Bm} := by
      ext p
      have hiff := DiscMarkovAux.stopTime_eq_iff_sJoin A ω₀ hmn p.1 p.2
      have hBnp := Set.ext_iff.mp hSBn p
      constructor
      · rintro ⟨hpS, hpM⟩
        refine ⟨hBnp.mp ⟨hpS, ?_⟩, hiff.mp hpM⟩
        show max (s : ℕ∞) (A.stopTime p.1 p.2) = (n : ℕ∞)
        rw [show A.stopTime p.1 p.2 = m from hpM, hmax]
      · rintro ⟨h1, h2⟩
        exact ⟨(hBnp.mpr h1).1, hiff.mpr h2⟩
    rw [hSm]
    set ε := DiscMarkovAux.epsAt A ω₀ n m with hε
    have hεm := DiscMarkovAux.measurableSet_epsAt_eq A ω₀ n m
    have hbk : ∀ (e : E) (ω' : ℕ → Z) (k : ℕ),
        |(if s + k < m then (1 : ℝ) else P.ga e (ω' (s + k - n)))| ≤ 1 := by
      intro e ω' k
      split_ifs
      · rw [abs_one]
      · rw [abs_of_nonneg (hga _ _).1]
        exact (hga _ _).2
    set GLf : ((Fin n → Z) × Ω) × (ℕ → Z) → ℝ := fun x => if x.1 ∈ Bn ∩ Bm then
      (1 - γ) * ∑' k : ℕ, γ ^ k * (if s + k < m then (1 : ℝ) else P.ga (ε x.1) (x.2 (s + k - n)))
      else 0 with hGL
    set GRf : ((Fin n → Z) × Ω) × (ℕ → Z) → ℝ := fun x => if x.1 ∈ Bn ∩ Bm then
      1 - γ ^ (m - s) * (1 - P.aμ (ε x.1)) else 0 with hGR
    have hGLm : Measurable GLf := by
      refine DiscMarkovAux.measurable_of_countable_index
        (κ := fun x : ((Fin n → Z) × Ω) × (ℕ → Z) => ε x.1) (fun e => measurable_fst (hεm e))
        (F := fun e x => if x.1 ∈ Bn ∩ Bm then
          (1 - γ) * ∑' k : ℕ, γ ^ k * (if s + k < m then (1 : ℝ) else P.ga e (x.2 (s + k - n)))
          else 0) (fun e => ?_)
      refine Measurable.ite (measurable_fst hB) ?_ measurable_const
      refine Measurable.const_mul (DiscMarkovAux.measurable_tsum_of_summable (fun k => ?_)
        (fun x : ((Fin n → Z) × Ω) × (ℕ → Z) => DiscMarkovAux.summable_disc hγ0 hγ1 (hbk e x.2))) _
      refine Measurable.const_mul ?_ _
      by_cases hk : s + k < m
      · simp only [hk, if_true]
        exact measurable_const
      · simp only [hk, if_false]
        exact (hmeas e).comp ((measurable_pi_apply _).comp measurable_snd)
    have hGRm : Measurable GRf :=
      DiscMarkovAux.measurable_of_countable_index
        (κ := fun x : ((Fin n → Z) × Ω) × (ℕ → Z) => ε x.1) (fun e => measurable_fst (hεm e))
        (F := fun e x => if x.1 ∈ Bn ∩ Bm then 1 - γ ^ (m - s) * (1 - P.aμ e) else 0)
        (fun e => Measurable.ite (measurable_fst hB) measurable_const measurable_const)
    have hGLb : ∀ x, |GLf x| ≤ 1 := by
      intro x
      simp only [hGL]
      split_ifs
      · have h := DiscMarkovAux.abs_tsum_disc_le hγ0 hγ1 (hbk (ε x.1) x.2)
        rw [abs_mul, abs_of_pos h1g]
        calc (1 - γ) * |∑' k : ℕ, γ ^ k *
              (if s + k < m then (1 : ℝ) else P.ga (ε x.1) (x.2 (s + k - n)))|
            ≤ (1 - γ) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left h h1g.le
          _ = 1 := by field_simp
      · rw [abs_zero]
        exact zero_le_one
    have hGRb : ∀ x, |GRf x| ≤ 1 := by
      intro x
      simp only [hGR]
      split_ifs
      · have h1 := haμ (ε x.1)
        have hp1 : γ ^ (m - s) ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
        have hp0 : 0 < γ ^ (m - s) := pow_pos hγ0 _
        rw [abs_le]
        constructor <;> nlinarith [h1.1, h1.2]
      · rw [abs_zero]
        exact zero_le_one
    have hGL0 : ∀ x : ((Fin n → Z) × Ω) × (ℕ → Z), x.1 ∉ Bn ∩ Bm → GLf x = 0 :=
      fun x hx => by simp only [hGL, if_neg hx]
    have hGR0 : ∀ x : ((Fin n → Z) × Ω) × (ℕ → Z), x.1 ∉ Bn ∩ Bm → GRf x = 0 :=
      fun x hx => by simp only [hGR, if_neg hx]
    have hrep : ∀ p : (ℕ → Z) × Ω, (DiscMarkovAux.sRestr n p.1, p.2) ∈ Bn ∩ Bm →
        A.stopTime p.1 p.2 = m ∧ A.ehat p.1 p.2 = ε (DiscMarkovAux.sRestr n p.1, p.2) := by
      intro p hp
      have hM : A.stopTime p.1 p.2 = m :=
        (DiscMarkovAux.stopTime_eq_iff_sJoin A ω₀ hmn p.1 p.2).mpr hp.2
      exact ⟨hM, DiscMarkovAux.ehat_eq_epsAt A ω₀ hmn hM⟩
    have hfL : ∀ p : (ℕ → Z) × Ω, (DiscMarkovAux.sRestr n p.1, p.2) ∈ Bn ∩ Bm →
        (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k)
          = GLf (DiscMarkovAux.sPhi n p) := by
      intro p hp
      obtain ⟨hM, hE⟩ := hrep p hp
      have hGLp : GLf (DiscMarkovAux.sPhi n p) = (1 - γ) * ∑' k : ℕ, γ ^ k *
          (if s + k < m then (1 : ℝ) else P.ga (ε (DiscMarkovAux.sRestr n p.1, p.2))
            (DiscMarkovAux.sShift n p.1 (s + k - n))) := by
        simp only [hGL]
        exact if_pos hp
      rw [hGLp]
      congr 1
      refine tsum_congr (fun k => ?_)
      congr 1
      unfold atil
      rw [hM, hE]
      by_cases hk : s + k < m
      · rw [if_pos (show ((s + k : ℕ) : ℕ∞) < (m : ℕ∞) by exact_mod_cast hk), if_pos hk]
      · rw [if_neg (show ¬ ((s + k : ℕ) : ℕ∞) < (m : ℕ∞) by exact_mod_cast hk), if_neg hk]
        have hnk : n ≤ s + k := max_le (by omega) (by omega)
        have hidx : n + (s + k - n) = s + k := by omega
        simp only [DiscMarkovAux.sShift, hidx]
    have hfR : ∀ p : (ℕ → Z) × Ω, (DiscMarkovAux.sRestr n p.1, p.2) ∈ Bn ∩ Bm →
        1 - γ ^ ((A.stopTime p.1 p.2).toNat - s) * (1 - P.aμ (A.ehat p.1 p.2))
          = GRf (DiscMarkovAux.sPhi n p) := by
      intro p hp
      obtain ⟨hM, hE⟩ := hrep p hp
      have hGRp : GRf (DiscMarkovAux.sPhi n p)
          = 1 - γ ^ (m - s) * (1 - P.aμ (ε (DiscMarkovAux.sRestr n p.1, p.2))) := by
        simp only [hGR]
        exact if_pos hp
      rw [hGRp, hM, hE, ENat.toNat_coe]
    calc ∫ p in {p : (ℕ → Z) × Ω | ((fun k : Fin n => p.1 k), p.2) ∈ Bn ∩ Bm},
          (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k) ∂(P.stream.prod ν)
        = ∫ q, ∫ ω', GLf (q, ω') ∂(Measure.infinitePi fun _ : ℕ => P.law)
            ∂((Measure.pi fun _ : Fin n => P.law).prod ν) :=
          DiscMarkovAux.setIntegral_markov P.law ν n hB hGLm hGLb hGL0 hfL
      _ = ∫ q, ∫ ω', GRf (q, ω') ∂(Measure.infinitePi fun _ : ℕ => P.law)
            ∂((Measure.pi fun _ : Fin n => P.law).prod ν) := by
          refine integral_congr_ae (ae_of_all _ (fun q => ?_))
          by_cases hq : q ∈ Bn ∩ Bm
          · have hIL' : ∀ ω' : ℕ → Z, GLf (q, ω') = (1 - γ) * ∑' k : ℕ, γ ^ k *
                (if s + k < m then (1 : ℝ) else P.ga (ε q) (ω' (s + k - n))) := fun ω' => by
              simp only [hGL]
              exact if_pos hq
            have hIR' : ∀ ω' : ℕ → Z, GRf (q, ω') = 1 - γ ^ (m - s) * (1 - P.aμ (ε q)) :=
              fun ω' => by
                simp only [hGR]
                exact if_pos hq
            have hmk : ∀ k, Measurable (fun ω' : ℕ → Z =>
                if s + k < m then (1 : ℝ) else P.ga (ε q) (ω' (s + k - n))) := by
              intro k
              by_cases hk : s + k < m
              · simp only [hk, if_true]
                exact measurable_const
              · simp only [hk, if_false]
                exact (hmeas (ε q)).comp (measurable_pi_apply _)
            have hkint : ∀ k, ∫ ω', (if s + k < m then (1 : ℝ) else P.ga (ε q) (ω' (s + k - n)))
                ∂(Measure.infinitePi fun _ : ℕ => P.law)
                = if k < m - s then 1 else P.aμ (ε q) := by
              intro k
              by_cases hk : s + k < m
              · rw [if_pos (show k < m - s by omega)]
                simp only [hk, if_true, integral_const, probReal_univ, one_smul]
              · rw [if_neg (show ¬ k < m - s by omega)]
                simp only [hk, if_false]
                exact DiscMarkovAux.integral_coord P.law (hmeas (ε q)) _
            simp only [hIL', hIR']
            rw [integral_const_mul, DiscMarkovAux.integral_tsum_disc _ hγ0 hγ1 hmk
              (fun k ω' => hbk (ε q) ω' k), integral_const, probReal_univ, one_smul]
            simp_rw [hkint]
            exact DiscMarkovAux.tsum_disc_ite hγ0 hγ1 (m - s) (P.aμ (ε q))
          · have h1 : ∀ ω' : ℕ → Z, GLf (q, ω') = 0 := fun ω' => hGL0 (q, ω') hq
            have h2 : ∀ ω' : ℕ → Z, GRf (q, ω') = 0 := fun ω' => hGR0 (q, ω') hq
            simp only [h1, h2]
      _ = _ := (DiscMarkovAux.setIntegral_markov P.law ν n hB hGRm hGRb hGR0 hfR).symm


/-- **Lemma B.1(a)**: `E[C_γ | 𝓕_M] = J_γ(M, ê)`, in integrated form, for a countable set of
ensembles (the paper's set of ensembles is finite). For an uncountable set the realized cost need
not be measurable, and the statement can fail. -/
theorem lemmaB1_a [Countable E] {cmax : ℝ} (hP : P.Valid cmax) (A : DiscProcedure E Z Ω) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {S : Set ((ℕ → Z) × Ω)} (hS : IsFN A.stopTime S) :
    ∫ p in S, P.Cgam γ A p.1 p.2 ∂(P.stream.prod ν) = ∫ p in S, P.Jgam γ A p.1 p.2 ∂(P.stream.prod ν) := by
  exact lemmaB1_a_of_countable P ν hP A hγ0 hγ1 hS

/-- **Lemma B.1(b)**: with probability at least `1 - δ'`,
`|C_γ - J_γ| ≤ c_max √(½ H log(2/δ'))`. -/
theorem lemmaB1_b {cmax : ℝ} (hP : P.Valid cmax) (A : DiscProcedure E Z Ω) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    1 - δ' ≤ (P.stream.prod ν).real {p | |P.Cgam γ A p.1 p.2 - P.Jgam γ A p.1 p.2|
      ≤ cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ'))} := by
  haveI := stream_isProb P
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure P.law
  have hcmax : 0 ≤ cmax :=
    (hP.c_nonneg P.triv z0).trans ((hP.c_le_call P.triv z0).trans (hP.call_le z0))
  set s := cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ')) with hs_def
  have hs0 : 0 ≤ s := mul_nonneg hcmax (Real.sqrt_nonneg _)
  set Good := {p : (ℕ → Z) × Ω | |P.Cgam γ A p.1 p.2 - P.Jgam γ A p.1 p.2| ≤ s} with hGood
  have step_m : ∀ (K : Set ((ℕ → Z) × Ω)), MeasurableSet K → K ⊆ Goodᶜ → ∀ m : ℕ,
      (P.stream.prod ν) (K ∩ {p | A.stopTime p.1 p.2 = m})
        ≤ ENNReal.ofReal δ' * (P.stream.prod ν) {p | A.stopTime p.1 p.2 = m} := by
    intro K hK hKG m
    have hMm := DiscMarkovAux.measurableSet_stopTime_eq A m
    have hbad := fun e => bad_fixed P hP hγ0 hγ1 e hδ0 hδ1
    unfold stream at hbad ⊢
    rw [DiscMarkovAux.measure_prod_split P.law ν m (hK.inter hMm),
      DiscMarkovAux.measure_prod_split P.law ν m hMm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun w => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun y => ?_)
    by_cases hex : ∃ ω₁, A.stopTime (DiscMarkovAux.sJoin m y ω₁) w = m
    · obtain ⟨ω₁, hω₁⟩ := hex
      have hall : ∀ ω', A.stopTime (DiscMarkovAux.sJoin m y ω') w = m := fun ω' =>
        (DiscMarkovAux.stopTime_congr A (DiscMarkovAux.sJoin_agree m y ω₁ ω') w).1 hω₁
      have hset2 : {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈
          {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m}} = Set.univ := by
        ext ω'
        simp [hall ω']
      rw [hset2, measure_univ, mul_one]
      set e := A.ehat (DiscMarkovAux.sJoin m y ω₁) w with he
      calc (Measure.infinitePi fun _ : ℕ => P.law)
            {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈ K ∩ {p | A.stopTime p.1 p.2 = m}}
          ≤ (Measure.infinitePi fun _ : ℕ => P.law)
            {ω | s < |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|} := by
            refine measure_mono (fun ω' hω' => ?_)
            simp only [Set.mem_setOf_eq, Set.mem_inter_iff] at hω' ⊢
            have hG := hKG hω'.1
            simp only [hGood, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hG
            have hee : A.ehat (DiscMarkovAux.sJoin m y ω') w = e :=
              (DiscMarkovAux.ehat_congr A (DiscMarkovAux.sJoin_agree m y ω₁ ω') w hω₁).symm
            rw [Cgam_sub_Jgam P hP hγ0 hγ1 A (hall ω'), hee] at hG
            simp only [DiscMarkovAux.sJoin_add] at hG
            rw [abs_mul, abs_of_pos (pow_pos hγ0 m)] at hG
            have hγm : γ ^ m ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
            have habs := abs_nonneg ((∑' k, γ ^ k * P.gc e (ω' k)) - 1 / (1 - γ) * P.cμ e)
            nlinarith
        _ ≤ ENNReal.ofReal δ' := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (hbad e)
    · push Not at hex
      have hempty : {ω' | (DiscMarkovAux.sJoin m y ω', w) ∈
          K ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m}} = ∅ := by
        ext ω'
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun _ h => hex ω' h
      rw [hempty, measure_empty]
      exact bot_le
  have step1 : ∀ K, MeasurableSet K → K ⊆ Goodᶜ →
      (P.stream.prod ν) K ≤ ENNReal.ofReal δ' := by
    intro K hK hKG
    have hcover : K ⊆ ⋃ m : ℕ, K ∩ {p | A.stopTime p.1 p.2 = m} := by
      intro p hp
      rcases DiscMarkovAux.stopTime_eq_top_or A p.1 p.2 with htop | ⟨m, hm⟩
      · exfalso
        have := hKG hp
        simp only [hGood, Set.mem_compl_iff, Set.mem_setOf_eq] at this
        rw [Cgam_eq_Jgam_of_top P γ A htop, sub_self, abs_zero] at this
        exact this hs0
      · exact Set.mem_iUnion.mpr ⟨m, hp, hm⟩
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun m : ℕ => {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m})) := by
      intro m m' hne
      refine Set.disjoint_left.mpr (fun p h1 h2 => hne ?_)
      simp only [Set.mem_setOf_eq] at h1 h2
      rw [h1] at h2
      exact_mod_cast h2
    calc (P.stream.prod ν) K
        ≤ (P.stream.prod ν) (⋃ m : ℕ, K ∩ {p | A.stopTime p.1 p.2 = m}) := measure_mono hcover
      _ ≤ ∑' m : ℕ, (P.stream.prod ν) (K ∩ {p | A.stopTime p.1 p.2 = m}) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal δ' * (P.stream.prod ν) {p | A.stopTime p.1 p.2 = m} :=
          ENNReal.tsum_le_tsum (fun m => step_m K hK hKG m)
      _ = ENNReal.ofReal δ' * (P.stream.prod ν) (⋃ m : ℕ, {p | A.stopTime p.1 p.2 = m}) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hdisj
            (fun m => DiscMarkovAux.measurableSet_stopTime_eq A m)]
      _ ≤ ENNReal.ofReal δ' * 1 := by
          gcongr
          exact prob_le_one
      _ = ENNReal.ofReal δ' := mul_one _
  set T := toMeasurable (P.stream.prod ν) Good with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTc : (P.stream.prod ν) Tᶜ ≤ ENNReal.ofReal δ' :=
    step1 Tᶜ hTm.compl (Set.compl_subset_compl.mpr (subset_toMeasurable _ _))
  have hμT : (P.stream.prod ν).real Good = (P.stream.prod ν).real T := by
    simp only [measureReal_def, hT, measure_toMeasurable]
  have hcompl : (P.stream.prod ν).real Tᶜ = 1 - (P.stream.prod ν).real T := by
    rw [measureReal_compl hTm, probReal_univ]
  have hTc' : (P.stream.prod ν).real Tᶜ ≤ δ' := ENNReal.toReal_le_of_le_ofReal hδ0.le hTc
  rw [hμT]
  linarith

/-- **Lemma B.1(b)**, last claim: the same bound for the realized discounted cost of a fixed
ensemble against `H c(e)`. -/
theorem lemmaB1_b_fixed {cmax : ℝ} (hP : P.Valid cmax) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (e : E) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    1 - δ' ≤ P.stream.real {ω | |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|
      ≤ cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ'))} := by
  haveI := stream_isProb P
  have hbad := bad_fixed P hP hγ0 hγ1 e hδ0 hδ1
  set s := cmax * Real.sqrt (1 / 2 * (1 / (1 - γ)) * Real.log (2 / δ'))
  have hunion : P.stream.real Set.univ
      ≤ P.stream.real {ω | s < |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|}
        + P.stream.real {ω | |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e| ≤ s} := by
    calc P.stream.real Set.univ
        = P.stream.real
            ({ω | s < |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e|}
              ∪ {ω | |(∑' t : ℕ, γ ^ t * P.gc e (ω t)) - 1 / (1 - γ) * P.cμ e| ≤ s}) := by
          congr 1
          ext ω
          simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
          exact lt_or_ge _ _ |>.symm.imp_right id |>.symm
      _ ≤ _ := measureReal_union_le _ _
  rw [probReal_univ] at hunion
  linarith

/-- **Proposition B.2(a)**, formula: the expected discounted agreement seen from time `s`,
`V_s = E[(1-γ) Σ_{k ≥ 0} γ^k ã_{s+k} | 𝓕_{max{s,M}}]`, equals `1 - γ^{(M-s)₊}(1 - a(ê))`, in
integrated form over the events of `𝓕_{max{s,M}}` on which `M < ∞`, for a countable set of
ensembles (the paper's set of ensembles is finite). -/
theorem propB2_a_formula [Countable E] (hmeas : ∀ e, Measurable (P.ga e))
    (hbin : ∀ e z, P.ga e z = 0 ∨ P.ga e z = 1) (A : DiscProcedure E Z Ω) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : ℕ) {S : Set ((ℕ → Z) × Ω)}
    (hS : IsFN (fun ω w => max (s : ℕ∞) (A.stopTime ω w)) S)
    (hfin : S ⊆ {p | A.stopTime p.1 p.2 < ⊤}) :
    ∫ p in S, (1 - γ) * ∑' k : ℕ, γ ^ k * P.atil A p.1 p.2 (s + k) ∂(P.stream.prod ν)
      = ∫ p in S, (1 - γ ^ ((A.stopTime p.1 p.2).toNat - s) * (1 - P.aμ (A.ehat p.1 p.2)))
          ∂(P.stream.prod ν) := by
  exact propB2_a_formula_of_countable P ν hmeas hbin A hγ0 hγ1 s hS hfin

end DiscPopulation

/-- **Proposition B.2(a)**, equivalences: for a decision with `M < ∞` and `μ = a(ê)`, requiring
`V_s = 1 - γ^{(M-s)₊}(1 - μ) ≥ α` for all `s` in a nonempty set `S` is equivalent to `μ ≥ α` if `S` is
unbounded or `M ≤ max S`, and to `μ ≥ 1 - (1-α) γ^{-(M - max S)}` otherwise, which every ensemble
satisfies once `M - max S ≥ m* = log(1-α)/log γ`. -/
theorem propB2_a_equiv {γ α μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (M : ℕ) {S : Set ℕ} (hS : S.Nonempty) :
    ((¬ BddAbove S ∨ M ≤ sSup S) →
      ((∀ s ∈ S, α ≤ 1 - γ ^ (M - s) * (1 - μ)) ↔ α ≤ μ)) ∧
    ((BddAbove S ∧ sSup S < M) →
      ((∀ s ∈ S, α ≤ 1 - γ ^ (M - s) * (1 - μ)) ↔ 1 - (1 - α) / γ ^ (M - sSup S) ≤ μ)) ∧
    ((BddAbove S ∧ sSup S < M) → Real.log (1 - α) / Real.log γ ≤ ((M - sSup S : ℕ) : ℝ) →
      1 - (1 - α) / γ ^ (M - sSup S) ≤ 0) := by
  have key : ∀ k : ℕ, α ≤ μ → α ≤ 1 - γ ^ k * (1 - μ) := by
    intro k h
    have hk0 : 0 < γ ^ k := pow_pos hγ0 k
    have hk1 : γ ^ k ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    by_cases hμ : μ ≤ 1
    · have : γ ^ k * (1 - μ) ≤ 1 - μ := by
        have h1 : 0 ≤ 1 - μ := by linarith
        nlinarith
      linarith
    · push Not at hμ
      have : γ ^ k * (1 - μ) < 0 := mul_neg_of_pos_of_neg hk0 (by linarith)
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hcase
    have hex : ∃ s ∈ S, M ≤ s := by
      by_cases hb : BddAbove S
      · rcases hcase with h | h
        · exact absurd hb h
        · exact ⟨sSup S, Nat.sSup_mem hS hb, h⟩
      · rw [not_bddAbove_iff] at hb
        obtain ⟨s, hs, hlt⟩ := hb M
        exact ⟨s, hs, hlt.le⟩
    obtain ⟨s, hs, hMs⟩ := hex
    constructor
    · intro hall
      have := hall s hs
      rw [Nat.sub_eq_zero_of_le hMs, pow_zero, one_mul] at this
      linarith
    · intro h s' _
      exact key _ h
  · rintro ⟨hb, hlt⟩
    have hmem : sSup S ∈ S := Nat.sSup_mem hS hb
    have hle : ∀ s ∈ S, s ≤ sSup S := fun s hs => le_csSup hb hs
    have hpos : 0 < γ ^ (M - sSup S) := pow_pos hγ0 _
    constructor
    · intro hall
      have h1 := hall (sSup S) hmem
      have h2 : γ ^ (M - sSup S) * (1 - μ) ≤ 1 - α := by linarith
      have h3 : 1 - μ ≤ (1 - α) / γ ^ (M - sSup S) := by
        rw [le_div_iff₀ hpos]
        linarith
      linarith
    · intro h s hs
      have h3 : 1 - μ ≤ (1 - α) / γ ^ (M - sSup S) := by linarith
      have h2 : (1 - μ) * γ ^ (M - sSup S) ≤ 1 - α := (le_div_iff₀ hpos).mp h3
      have hsle := hle s hs
      have hk : M - sSup S ≤ M - s := by omega
      have hpow : γ ^ (M - s) ≤ γ ^ (M - sSup S) := pow_le_pow_of_le_one hγ0.le hγ1.le hk
      have hpos' : 0 < γ ^ (M - s) := pow_pos hγ0 _
      by_cases hμ : μ ≤ 1
      · have h1 : 0 ≤ 1 - μ := by linarith
        have : γ ^ (M - s) * (1 - μ) ≤ γ ^ (M - sSup S) * (1 - μ) :=
          mul_le_mul_of_nonneg_right hpow h1
        linarith
      · push Not at hμ
        have : γ ^ (M - s) * (1 - μ) < 0 := mul_neg_of_pos_of_neg hpos' (by linarith)
        linarith
  · rintro ⟨hb, hlt⟩ hlog
    set k := M - sSup S with hk
    have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
    have h1α : 0 < 1 - α := by linarith
    have hpos : 0 < γ ^ k := pow_pos hγ0 _
    have h1 : (k : ℝ) * Real.log γ ≤ Real.log (1 - α) := by
      rwa [div_le_iff_of_neg hlogγ] at hlog
    have h2 : Real.log (γ ^ k) ≤ Real.log (1 - α) := by
      rw [Real.log_pow]
      exact h1
    have h3 : γ ^ k ≤ 1 - α := (Real.log_le_log_iff hpos h1α).mp h2
    have h4 : 1 ≤ (1 - α) / γ ^ k := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith

/-- The effective sample size `N_γ = (1+γ)/(1-γ)` and the margin `ρ_γ(δ') = √(log(1/δ')/(2N_γ))`. -/
noncomputable def Ngam (γ : ℝ) : ℝ := (1 + γ) / (1 - γ)
noncomputable def rhoGam (γ δ' : ℝ) : ℝ := Real.sqrt (Real.log (1 / δ') / (2 * Ngam γ))

namespace DiscPopulation

variable (P : DiscPopulation E Z) [IsProbabilityMeasure P.law] (ν : Measure Ω)
  [IsProbabilityMeasure ν]

/-- With countably many ensembles: if, for every ensemble satisfying `Cond`, the discounted agreement
of a fresh stream satisfies `Bad` with probability at most `δ'`, then so does the discounted
agreement after the commitment, on every event of `𝓕_M` on which `M < ∞` and `Cond (ê)` hold. -/
private theorem bad_after_stop [Countable E] (hmeas : ∀ e, Measurable (P.ga e))
    (hga : ∀ e z, 0 ≤ P.ga e z ∧ P.ga e z ≤ 1) (A : DiscProcedure E Z Ω) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {δ' : ℝ} (hδ0 : 0 ≤ δ') {Cond : E → Prop} {Bad : ℝ → Prop}
    (hBad : MeasurableSet {v | Bad v})
    (hfresh : ∀ e, Cond e →
      P.stream {ω' | Bad ((1 - γ) * ∑' k, γ ^ k * P.ga e (ω' k))} ≤ ENNReal.ofReal δ')
    {S : Set ((ℕ → Z) × Ω)} (hS : IsFN A.stopTime S) (hfin : S ⊆ {p | A.stopTime p.1 p.2 < ⊤})
    (hcond : S ⊆ {p | Cond (A.ehat p.1 p.2)}) :
    (P.stream.prod ν).real (S ∩ {p | Bad (P.Agam γ A p.1 p.2)})
      ≤ δ' * (P.stream.prod ν).real S := by
  classical
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure P.law
  haveI := stream_isProb P
  set ω₀ : ℕ → Z := fun _ => z0 with hω₀
  have hbk : ∀ (e : E) (ω' : ℕ → Z) (k : ℕ), |P.ga e (ω' k)| ≤ 1 := fun e ω' k => by
    rw [abs_of_nonneg (hga _ _).1]
    exact (hga _ _).2
  have hVm : ∀ e, Measurable (fun ω' : ℕ → Z => (1 - γ) * ∑' k, γ ^ k * P.ga e (ω' k)) :=
    fun e => (DiscMarkovAux.measurable_tsum_of_summable
      (fun k => ((hmeas e).comp (measurable_pi_apply k)).const_mul _)
      (fun ω' => DiscMarkovAux.summable_disc hγ0 hγ1 (hbk e ω'))).const_mul _
  have hst : P.stream = Measure.infinitePi (fun _ : ℕ => P.law) := rfl
  have hstep : ∀ m : ℕ, (P.stream.prod ν)
      (S ∩ {p | A.stopTime p.1 p.2 = m} ∩ {p | Bad (P.Agam γ A p.1 p.2)})
      ≤ ENNReal.ofReal δ' * (P.stream.prod ν) (S ∩ {p | A.stopTime p.1 p.2 = m}) := by
    intro m
    obtain ⟨B, hB, hSB⟩ := hS.2 m
    set ε := DiscMarkovAux.epsAt A ω₀ m m with hε
    have hεm := DiscMarkovAux.measurableSet_epsAt_eq A ω₀ m m
    set T : Set (((Fin m → Z) × Ω) × (ℕ → Z)) :=
      {x | x.1 ∈ B ∧ Bad ((1 - γ) * ∑' k, γ ^ k * P.ga (ε x.1) (x.2 k))} with hT
    have hTm : MeasurableSet T := by
      refine (measurable_fst hB).inter ?_
      exact DiscMarkovAux.measurableSet_of_countable_index
        (κ := fun x : ((Fin m → Z) × Ω) × (ℕ → Z) => ε x.1) (fun e => measurable_fst (hεm e))
        (T := fun e => {x : ((Fin m → Z) × Ω) × (ℕ → Z) |
          Bad ((1 - γ) * ∑' k, γ ^ k * P.ga e (x.2 k))})
        (fun e => ((hVm e).comp measurable_snd) hBad)
    have hpre : S ∩ {p | A.stopTime p.1 p.2 = m} ∩ {p | Bad (P.Agam γ A p.1 p.2)}
        = DiscMarkovAux.sPhi m ⁻¹' T := by
      ext p
      constructor
      · rintro ⟨hpS, hbad⟩
        have hM : A.stopTime p.1 p.2 = m := hpS.2
        have hp : p ∈ {p : (ℕ → Z) × Ω | ((fun k : Fin m => p.1 k), p.2) ∈ B} := by
          rw [← hSB]
          exact hpS
        refine ⟨hp, ?_⟩
        have hbad' : Bad (P.Agam γ A p.1 p.2) := hbad
        unfold Agam at hbad'
        rw [hM, ENat.toNat_coe, DiscMarkovAux.ehat_eq_epsAt A ω₀ le_rfl hM] at hbad'
        exact hbad'
      · rintro ⟨hp, hbad⟩
        have hpS : p ∈ S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m} := by
          rw [hSB]
          exact hp
        have hM : A.stopTime p.1 p.2 = m := hpS.2
        refine ⟨hpS, ?_⟩
        show Bad (P.Agam γ A p.1 p.2)
        unfold Agam
        rw [hM, ENat.toNat_coe, DiscMarkovAux.ehat_eq_epsAt A ω₀ le_rfl hM]
        exact hbad
    rw [hpre, hSB, hst, DiscMarkovAux.measure_sPhi_preimage P.law ν m hTm,
      DiscMarkovAux.measure_sRestr_mem P.law ν m hB, ← lintegral_indicator_one hB,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun q => ?_)
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq, Pi.one_apply, mul_one]
      have hcq : Cond (ε q) := by
        have hp : (DiscMarkovAux.sJoin m q.1 ω₀, q.2)
            ∈ S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m} := by
          rw [hSB]
          show ((fun k : Fin m => DiscMarkovAux.sJoin m q.1 ω₀ k), q.2) ∈ B
          rw [DiscMarkovAux.sJoin_fin]
          exact hq
        have h1 : Cond (A.ehat (DiscMarkovAux.sJoin m q.1 ω₀) q.2) := hcond hp.1
        have hM' : A.stopTime (DiscMarkovAux.sJoin m q.1 ω₀) q.2 = m := hp.2
        rw [DiscMarkovAux.ehat_eq_epsAt A ω₀ le_rfl hM', DiscMarkovAux.sRestr_sJoin] at h1
        exact h1
      have hsec : Prod.mk q ⁻¹' T
          = {ω' | Bad ((1 - γ) * ∑' k, γ ^ k * P.ga (ε q) (ω' k))} := by
        ext ω'
        simp only [Set.mem_preimage, hT, Set.mem_setOf_eq, hq, true_and]
      rw [hsec]
      exact hfresh (ε q) hcq
    · rw [Set.indicator_of_notMem hq, mul_zero]
      have hsec : Prod.mk q ⁻¹' T = ∅ := by
        ext ω'
        simp only [Set.mem_preimage, hT, Set.mem_setOf_eq, hq, false_and,
          Set.mem_empty_iff_false]
      rw [hsec, measure_empty]
  -- summing over the values of the stopping time
  have hSU : S = ⋃ m : ℕ, S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m} := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (hfin hp))
      exact ⟨m, hp, hm.symm⟩
    · rintro ⟨_, hp, _⟩
      exact hp
  have hmS : ∀ m : ℕ, MeasurableSet (S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m}) :=
    fun m => hS.1.inter (DiscMarkovAux.measurableSet_stopTime_eq A m)
  have hdisj : Pairwise (Function.onFun Disjoint
      fun m : ℕ => S ∩ {p : (ℕ → Z) × Ω | A.stopTime p.1 p.2 = m}) := by
    intro a b hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro p ⟨_, hpa⟩ ⟨_, hpb⟩
    exact hab (by exact_mod_cast hpa.symm.trans hpb)
  have hmeasure : (P.stream.prod ν) (S ∩ {p | Bad (P.Agam γ A p.1 p.2)})
      ≤ ENNReal.ofReal δ' * (P.stream.prod ν) S := by
    calc (P.stream.prod ν) (S ∩ {p | Bad (P.Agam γ A p.1 p.2)})
        = (P.stream.prod ν) (⋃ m : ℕ,
            S ∩ {p | A.stopTime p.1 p.2 = m} ∩ {p | Bad (P.Agam γ A p.1 p.2)}) := by
          rw [← Set.iUnion_inter, ← hSU]
      _ ≤ ∑' m : ℕ, (P.stream.prod ν)
            (S ∩ {p | A.stopTime p.1 p.2 = m} ∩ {p | Bad (P.Agam γ A p.1 p.2)}) :=
          measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal δ' * (P.stream.prod ν) (S ∩ {p | A.stopTime p.1 p.2 = m}) :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal δ' * (P.stream.prod ν) S := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hmS, ← hSU]
  calc (P.stream.prod ν).real (S ∩ {p | Bad (P.Agam γ A p.1 p.2)})
      ≤ (ENNReal.ofReal δ' * (P.stream.prod ν) S).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          hmeasure
    _ = δ' * (P.stream.prod ν).real S := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0]
        rfl

/-- **Proposition B.2(b)** for countably many ensembles. -/
private theorem propB2_b_of_countable [Countable E] (hmeas : ∀ e, Measurable (P.ga e))
    (hbin : ∀ e z, P.ga e z = 0 ∨ P.ga e z = 1) (A : DiscProcedure E Z Ω) {γ α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1)
    {S : Set ((ℕ → Z) × Ω)} (hS : IsFN A.stopTime S)
    (hfin : S ⊆ {p | A.stopTime p.1 p.2 < ⊤}) :
    (S ⊆ {p | α + rhoGam γ δ' ≤ P.aμ (A.ehat p.1 p.2)} →
      (P.stream.prod ν).real (S ∩ {p | P.Agam γ A p.1 p.2 < α})
        ≤ δ' * (P.stream.prod ν).real S) ∧
    (S ⊆ {p | P.aμ (A.ehat p.1 p.2) ≤ α - rhoGam γ δ'} →
      (P.stream.prod ν).real (S ∩ {p | α ≤ P.Agam γ A p.1 p.2})
        ≤ δ' * (P.stream.prod ν).real S) := by
  haveI := stream_isProb P
  have hga : ∀ e z, 0 ≤ P.ga e z ∧ P.ga e z ≤ 1 := fun e z => by
    rcases hbin e z with h | h <;> rw [h] <;> norm_num
  have h1g : 0 < 1 - γ := by linarith
  have hne : 1 - γ ≠ 0 := h1g.ne'
  have hne2 : 1 + γ ≠ 0 := by linarith
  have hN : 0 < Ngam γ := by
    unfold Ngam
    exact div_pos (by linarith) h1g
  have hlog : 0 < Real.log (1 / δ') := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hρ0 : 0 < rhoGam γ δ' := Real.sqrt_pos.mpr (div_pos hlog (by linarith))
  have hρsq : rhoGam γ δ' ^ 2 = Real.log (1 / δ') / (2 * Ngam γ) :=
    Real.sq_sqrt (div_pos hlog (by linarith)).le
  set ρ := rhoGam γ δ' with hρ
  set s := ρ / (1 - γ) with hs
  have hs0 : 0 < s := div_pos hρ0 h1g
  have hexp : Real.exp (-2 * s ^ 2 * (1 - γ ^ 2) / 1 ^ 2) = δ' := by
    have h2 : s ^ 2 * (1 - γ ^ 2) = ρ ^ 2 * Ngam γ := by
      rw [hs]
      unfold Ngam
      field_simp
      try ring
    have h3 : 2 * (ρ ^ 2 * Ngam γ) = Real.log (1 / δ') := by
      rw [hρsq]
      field_simp
    have h1 : -2 * s ^ 2 * (1 - γ ^ 2) / 1 ^ 2 = -Real.log (1 / δ') := by
      rw [one_pow, div_one, ← h3, ← h2]
      ring
    rw [h1, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  have hsum : ∀ e (ω' : ℕ → Z), Summable (fun k => γ ^ k * P.ga e (ω' k)) := fun e ω' =>
    DiscMarkovAux.summable_disc hγ0 hγ1 (B := 1)
      (fun k => by rw [abs_of_nonneg (hga _ _).1]; exact (hga _ _).2)
  have hgeo : Summable (fun k : ℕ => γ ^ k) := summable_geometric_of_lt_one hγ0.le hγ1
  have hdev : ∀ e (ω' : ℕ → Z) (c : ℝ), ∑' k, γ ^ k * (P.ga e (ω' k) - c)
      = (∑' k, γ ^ k * P.ga e (ω' k)) - c / (1 - γ) := by
    intro e ω' c
    simp_rw [mul_sub]
    rw [(hsum e ω').tsum_sub (hgeo.mul_right c), DiscMarkovAux.tsum_disc_const hγ0 hγ1]
  have hfin' : ∀ X : Set (ℕ → Z), P.stream X = ENNReal.ofReal (P.stream.real X) := fun X =>
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  constructor
  · intro hcond
    refine bad_after_stop P ν hmeas hga A hγ0 hγ1 hδ0.le (Cond := fun e => α + ρ ≤ P.aμ e)
      (Bad := fun v => v < α) measurableSet_Iio (fun e he => ?_) hS hfin hcond
    have he' : α + ρ ≤ P.aμ e := he
    have hh := DiscMarkovAux.hoeffding_disc_upper P.law (hmeas e).neg (lo := -1) (hi := 0)
      (by norm_num) (fun z => ⟨by linarith [(hga e z).2], by linarith [(hga e z).1]⟩)
      hγ0 hγ1 hs0
    rw [show (0 : ℝ) - -1 = 1 by norm_num, hexp] at hh
    rw [hfin']
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono (fun ω' hω' => ?_)
      (measure_ne_top _ _)) hh)
    simp only [Set.mem_setOf_eq] at hω' ⊢
    have h1 : ∑' t, γ ^ t * ((-P.ga e) (ω' t) - ∫ z, (-P.ga e) z ∂P.law)
        = P.aμ e / (1 - γ) - ∑' t, γ ^ t * P.ga e (ω' t) := by
      have : ∀ t, γ ^ t * ((-P.ga e) (ω' t) - ∫ z, (-P.ga e) z ∂P.law)
          = -(γ ^ t * (P.ga e (ω' t) - P.aμ e)) := by
        intro t
        simp only [Pi.neg_apply, integral_neg]
        unfold aμ
        ring
      rw [tsum_congr this, tsum_neg, hdev]
      ring
    refine le_of_le_of_eq ?_ h1.symm
    have key : ρ ≤ P.aμ e - (1 - γ) * ∑' t, γ ^ t * P.ga e (ω' t) := by linarith
    calc s = ρ / (1 - γ) := hs
      _ ≤ (P.aμ e - (1 - γ) * ∑' t, γ ^ t * P.ga e (ω' t)) / (1 - γ) :=
          div_le_div_of_nonneg_right key h1g.le
      _ = P.aμ e / (1 - γ) - ∑' t, γ ^ t * P.ga e (ω' t) := by
          rw [sub_div, mul_div_cancel_left₀ _ hne]
  · intro hcond
    refine bad_after_stop P ν hmeas hga A hγ0 hγ1 hδ0.le (Cond := fun e => P.aμ e ≤ α - ρ)
      (Bad := fun v => α ≤ v) measurableSet_Ici (fun e he => ?_) hS hfin hcond
    have he' : P.aμ e ≤ α - ρ := he
    have hh := DiscMarkovAux.hoeffding_disc_upper P.law (hmeas e) (lo := 0) (hi := 1)
      one_pos (hga e) hγ0 hγ1 hs0
    rw [sub_zero, hexp] at hh
    rw [hfin']
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono (fun ω' hω' => ?_)
      (measure_ne_top _ _)) hh)
    simp only [Set.mem_setOf_eq] at hω' ⊢
    have h1 : ∑' t, γ ^ t * (P.ga e (ω' t) - ∫ z, P.ga e z ∂P.law)
        = ∑' t, γ ^ t * P.ga e (ω' t) - P.aμ e / (1 - γ) := hdev e ω' (P.aμ e)
    refine le_of_le_of_eq ?_ h1.symm
    have key : ρ ≤ (1 - γ) * ∑' t, γ ^ t * P.ga e (ω' t) - P.aμ e := by linarith
    calc s = ρ / (1 - γ) := hs
      _ ≤ ((1 - γ) * ∑' t, γ ^ t * P.ga e (ω' t) - P.aμ e) / (1 - γ) :=
          div_le_div_of_nonneg_right key h1g.le
      _ = ∑' t, γ ^ t * P.ga e (ω' t) - P.aμ e / (1 - γ) := by
          rw [sub_div, mul_div_cancel_left₀ _ hne]


/-- **Proposition B.2(b)**: on the events of `𝓕_M` with `M < ∞`, if `a(ê) ≥ α + ρ_γ(δ')` then
`Pr(A_γ < α | 𝓕_M) ≤ δ'`, and if `a(ê) ≤ α - ρ_γ(δ')` then `Pr(A_γ ≥ α | 𝓕_M) ≤ δ'`, for a countable set of
ensembles (the paper's set of ensembles is finite). -/
theorem propB2_b [Countable E] (hmeas : ∀ e, Measurable (P.ga e)) (hbin : ∀ e z, P.ga e z = 0 ∨ P.ga e z = 1)
    (A : DiscProcedure E Z Ω) {γ α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' < 1) {S : Set ((ℕ → Z) × Ω)}
    (hS : IsFN A.stopTime S) (hfin : S ⊆ {p | A.stopTime p.1 p.2 < ⊤}) :
    (S ⊆ {p | α + rhoGam γ δ' ≤ P.aμ (A.ehat p.1 p.2)} →
      (P.stream.prod ν).real (S ∩ {p | P.Agam γ A p.1 p.2 < α})
        ≤ δ' * (P.stream.prod ν).real S) ∧
    (S ⊆ {p | P.aμ (A.ehat p.1 p.2) ≤ α - rhoGam γ δ'} →
      (P.stream.prod ν).real (S ∩ {p | α ≤ P.Agam γ A p.1 p.2})
        ≤ δ' * (P.stream.prod ν).real S) := by
  exact propB2_b_of_countable P ν hmeas hbin A hγ0 hγ1 hδ0 hδ1 hS hfin

end DiscPopulation

end CertifiedEnsembles
