import CertifiedEnsembles.KL

/-!
# Lower bounds on the finite stream (Appendix A.5)

Definition A.1 (explore-then-commit procedures, uniform safety), Lemma A.5 (two-point hard
instance) and Theorems 4 and 5, for instances with one benchmark model and one candidate model and
the labels `{0, 1}` (`false`, `true`).

A procedure observes the data of the queries in the order of their arrival. After `m` fully observed
queries, it either continues (`none`) or stops and deploys an ensemble (`some e`), and this decision
depends only on the data of the first `m` queries and on its internal randomization `w ∈ Ω`, drawn
from a probability measure `ν`. The first such `m ≤ T` is the stopping time `M`, and `M = T` if the
procedure never stops; the decision at `M` is the `𝓕_M`-measurable ensemble `ê`. Conversely, every
stopping time `M` and `𝓕_M`-measurable `ê` in the sense of Definition A.1 define such a procedure.
Probabilities refer to the uniformly random order of the queries and to `w`.

The uniform safety hypothesis quantifies over all instances with two models, which is weaker than
uniform safety over all instances, so that the lower bounds below apply to every uniformly safe
procedure of the paper.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace CertifiedEnsembles

namespace Lower

/-- The ensembles of an instance with one candidate model: the trivial ensemble `0` and the ensemble
`e = ({1}, 1)`. -/
inductive Ens2
  | triv
  | cand
  deriving DecidableEq, Fintype

/-- The data of one query: the answers of the benchmark model and of the candidate model (`none`
for an invalid response) and the costs of their calls. -/
structure Obs2 where
  y0 : Option Bool
  y1 : Option Bool
  c0 : ℝ
  c1 : ℝ

instance : Inhabited Obs2 := ⟨⟨none, none, 0, 0⟩⟩

/-- The agreement indicator `a_{et}`: the ensemble `e = ({1}, 1)` returns the answer of the candidate
model if it is valid and falls back to the benchmark model otherwise. -/
def agree : Ens2 → Obs2 → ℝ
  | Ens2.triv, _ => 1
  | Ens2.cand, o =>
    match o.y1 with
    | none => 1
    | some y => if o.y0 = some y then 1 else 0

/-- The cost `c_{et}` of the sequential execution (A.7). -/
def cost : Ens2 → Obs2 → ℝ
  | Ens2.triv, o => o.c0
  | Ens2.cand, o => o.c1 + if o.y1 = none then o.c0 else 0

/-- The full-observation cost `c^all_t`. -/
def call (o : Obs2) : ℝ := o.c0 + o.c1

/-- An instance: the data of `T` queries with nonnegative costs. -/
def ValidInst {T : ℕ} (inst : Fin T → Obs2) : Prop := ∀ q, 0 ≤ (inst q).c0 ∧ 0 ≤ (inst q).c1

/-- The data of the query at position `t` when the queries arrive in the order `σ`. -/
def obsSeq {T : ℕ} (inst : Fin T → Obs2) (σ : Equiv.Perm (Fin T)) (t : ℕ) : Obs2 :=
  if h : t < T then inst (σ ⟨t, h⟩) else default

/-- The agreement `a(e)` and the mean cost `c(e)` of an ensemble on an instance. -/
noncomputable def aBar {T : ℕ} (inst : Fin T → Obs2) (e : Ens2) : ℝ := (∑ q, agree e (inst q)) / T
noncomputable def cBar {T : ℕ} (inst : Fin T → Obs2) (e : Ens2) : ℝ := (∑ q, cost e (inst q)) / T

/-- An explore-then-commit procedure (Definition A.1) for instances with two models. -/
structure Procedure (Ω : Type*) [MeasurableSpace Ω] where
  /-- The decision after `m` fully observed queries with data `o 0, …, o (m-1)`. -/
  dec : ℕ → (ℕ → Obs2) → Ω → Option Ens2
  /-- The decision after `m` queries depends only on the data of these queries. -/
  adapted : ∀ m (o o' : ℕ → Obs2) w, (∀ t < m, o t = o' t) → dec m o w = dec m o' w
  /-- The decision is a measurable function of the internal randomization. -/
  meas : ∀ m o (x : Option Ens2), MeasurableSet {w | dec m o w = x}

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Procedure

variable (P : Procedure Ω)

open Classical in
/-- The exploration length `M ∈ {0, …, T}`. -/
noncomputable def M (T : ℕ) (o : ℕ → Obs2) (w : Ω) : ℕ :=
  if h : ∃ m, m ≤ T ∧ P.dec m o w ≠ none then Nat.find h else T

/-- The deployed ensemble `ê` (irrelevant if `M = T`). -/
noncomputable def ehat (T : ℕ) (o : ℕ → Obs2) (w : Ω) : Ens2 :=
  (P.dec (P.M T o w) o w).getD Ens2.triv

/-- The agreement `A(M, ê)` of (1). -/
noncomputable def Agr (T : ℕ) (o : ℕ → Obs2) (w : Ω) : ℝ :=
  ((P.M T o w : ℝ) + ∑ t ∈ Finset.Ico (P.M T o w) T, agree (P.ehat T o w) (o t)) / T

/-- The total cost `C_tot(M, ê)` of (1). -/
noncomputable def Ctot (T : ℕ) (o : ℕ → Obs2) (w : Ω) : ℝ :=
  ∑ t ∈ Finset.range (P.M T o w), call (o t)
    + ∑ t ∈ Finset.Ico (P.M T o w) T, cost (P.ehat T o w) (o t)

/-- The event `E_m = {M < m and the procedure deploys e}`. -/
def Em (T m : ℕ) (o : ℕ → Obs2) (w : Ω) : Prop := P.M T o w < m ∧ P.ehat T o w = Ens2.cand

end Procedure

/-- The probability of an event under the uniformly random order and the internal randomization. -/
noncomputable def prob {T : ℕ} (ν : Measure Ω) (S : Equiv.Perm (Fin T) → Ω → Prop) : ℝ :=
  (∑ σ : Equiv.Perm (Fin T), ν.real {w | S σ w}) / T.factorial

/-- The expectation under the uniformly random order and the internal randomization. -/
noncomputable def expect {T : ℕ} (ν : Measure Ω) (f : Equiv.Perm (Fin T) → Ω → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin T), ∫ w, f σ w ∂ν) / T.factorial

/-- Uniform `δ`-safety (Definition A.1): `Pr(A(M, ê) ≥ α) ≥ 1 - δ` on every instance. -/
def UniformlySafe (P : Procedure Ω) (ν : Measure Ω) (T : ℕ) (α δ : ℝ) : Prop :=
  ∀ inst : Fin T → Obs2, ValidInst inst →
    1 - δ ≤ prob ν (fun σ w => α ≤ P.Agr T (obsSeq inst σ) w)

/-! ## The two-point hard instance -/

/-- The instance with `N` agreements: the benchmark model answers `0` at cost `cmax`, and the
candidate model answers at cost `0`, with the label `0` on the queries `q < N` and the label `1` on
the others. For `cmax = 1` and `N = N_±` these are the instances `I_±` of Lemma A.5; multiplying all
costs by `cmax` gives the instances of the proofs of Theorems 4 and 5. -/
def hardInst (T N : ℕ) (cmax : ℝ) : Fin T → Obs2 :=
  fun q => ⟨some false, some (decide (N ≤ q.val)), cmax, 0⟩

noncomputable def DeltaAlpha (α : ℝ) : ℝ := min (α / 8) ((1 - α) / 6)
noncomputable def LambdaAlpha (α : ℝ) : ℝ := 144 / (α * (1 - α))
/-- `N_± = ⌊(α ± 2Δ) T⌋`. -/
noncomputable def Nplus (α Δ : ℝ) (T : ℕ) : ℕ := ⌊(α + 2 * Δ) * T⌋₊
noncomputable def Nminus (α Δ : ℝ) (T : ℕ) : ℕ := ⌊(α - 2 * Δ) * T⌋₊

/-- The law `Pr^{(m)}` of the first `m` observed agreement indicators of `e` on the instance with
`N` agreements, as a distribution on `{0,1}^m`. -/
noncomputable def zLaw (T N m : ℕ) (z : Fin m → Bool) : ℝ :=
  uprob (fun σ : Equiv.Perm (Fin T) =>
    ∀ k : Fin m, agree Ens2.cand (obsSeq (hardInst T N 1) σ k) = if z k then 1 else 0)

/-- The standing assumptions of Lemma A.5. -/
structure A5Hyp (α Δ : ℝ) (T m : ℕ) : Prop where
  α_pos : 0 < α
  α_lt_one : α < 1
  Δ_pos : 0 < Δ
  Δ_le : Δ ≤ DeltaAlpha α
  one_le_m : 1 ≤ m
  m_le : (m : ℝ) ≤ Δ * T
  two_div_T : 2 / (T : ℝ) ≤ Δ

/-! ## Auxiliary facts

The decisions of a procedure determine `M`, `ê` and `E_m`; the events and costs are measurable in
the internal randomization because they depend on it only through the finitely many decisions after
`0, …, T` queries. -/

namespace FiniteAux

/-! ### The exploration length and the deployed ensemble -/

theorem M_le (P : Procedure Ω) (T : ℕ) (o : ℕ → Obs2) (w : Ω) : P.M T o w ≤ T := by
  unfold Procedure.M
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- `M` depends only on the decisions after `0, …, T` queries. -/
theorem M_congr (P : Procedure Ω) {T : ℕ} {o o' : ℕ → Obs2} {w w' : Ω}
    (h : ∀ j ≤ T, P.dec j o w = P.dec j o' w') : P.M T o w = P.M T o' w' := by
  unfold Procedure.M
  by_cases h1 : ∃ m, m ≤ T ∧ P.dec m o w ≠ none
  · have h2 : ∃ m, m ≤ T ∧ P.dec m o' w' ≠ none := by
      obtain ⟨m, hm, hne⟩ := h1
      exact ⟨m, hm, by rwa [← h m hm]⟩
    rw [dif_pos h1, dif_pos h2]
    apply le_antisymm
    · apply Nat.find_min' h1
      obtain ⟨hs1, hs2⟩ := Nat.find_spec h2
      exact ⟨hs1, by rwa [h _ hs1]⟩
    · apply Nat.find_min' h2
      obtain ⟨hs1, hs2⟩ := Nat.find_spec h1
      exact ⟨hs1, by rwa [← h _ hs1]⟩
  · have h2 : ¬ ∃ m, m ≤ T ∧ P.dec m o' w' ≠ none := by
      rintro ⟨m, hm, hne⟩
      exact h1 ⟨m, hm, by rwa [h m hm]⟩
    rw [dif_neg h1, dif_neg h2]

/-- `ê` depends only on the decisions after `0, …, T` queries. -/
theorem ehat_congr (P : Procedure Ω) {T : ℕ} {o o' : ℕ → Obs2} {w w' : Ω}
    (h : ∀ j ≤ T, P.dec j o w = P.dec j o' w') : P.ehat T o w = P.ehat T o' w' := by
  unfold Procedure.ehat
  rw [M_congr P h, h _ (M_le P T o' w')]

/-- `E_m` occurs if and only if the procedure stops after some `k < m` queries and deploys `e`. -/
theorem Em_iff (P : Procedure Ω) (T m : ℕ) (o : ℕ → Obs2) (w : Ω) :
    P.Em T m o w ↔
      ∃ k < m, k ≤ T ∧ P.dec k o w = some Ens2.cand ∧ ∀ j < k, P.dec j o w = none := by
  unfold Procedure.Em Procedure.ehat Procedure.M
  by_cases h : ∃ m, m ≤ T ∧ P.dec m o w ≠ none
  · rw [dif_pos h]
    constructor
    · rintro ⟨hlt, he⟩
      refine ⟨Nat.find h, hlt, (Nat.find_spec h).1, ?_, ?_⟩
      · obtain ⟨_, hne⟩ := Nat.find_spec h
        cases hd : P.dec (Nat.find h) o w with
        | none => exact absurd hd hne
        | some e => rw [hd] at he; simp at he; rw [he]
      · intro j hj
        have := Nat.find_min h hj
        by_contra hne
        exact this ⟨le_trans hj.le (Nat.find_spec h).1, hne⟩
    · rintro ⟨k, hkm, hkT, hk, hj⟩
      have hfk : Nat.find h = k := by
        apply le_antisymm
        · exact Nat.find_min' h ⟨hkT, by rw [hk]; simp⟩
        · by_contra hlt
          exact (Nat.find_spec h).2 (hj _ (Nat.lt_of_not_le hlt))
      rw [hfk, hk]
      exact ⟨hkm, rfl⟩
  · rw [dif_neg h]
    constructor
    · rintro ⟨_, he⟩
      exfalso
      have : P.dec T o w = none := by
        by_contra hne
        exact h ⟨T, le_rfl, hne⟩
      rw [this] at he
      simp at he
    · rintro ⟨k, _, hkT, hk, _⟩
      exact absurd ⟨k, hkT, by rw [hk]; simp⟩ h

/-- `E_m` depends only on the data of the first `m` queries. -/
theorem Em_congr (P : Procedure Ω) {T m : ℕ} {o o' : ℕ → Obs2} {w : Ω}
    (h : ∀ t < m, o t = o' t) : P.Em T m o w ↔ P.Em T m o' w := by
  rw [Em_iff, Em_iff]
  have hd : ∀ k < m, P.dec k o w = P.dec k o' w := fun k hk =>
    P.adapted k o o' w (fun t ht => h t (lt_trans ht hk))
  constructor
  · rintro ⟨k, hkm, hkT, hk, hj⟩
    exact ⟨k, hkm, hkT, by rw [← hd k hkm]; exact hk,
      fun j hjk => by rw [← hd j (lt_trans hjk hkm)]; exact hj j hjk⟩
  · rintro ⟨k, hkm, hkT, hk, hj⟩
    exact ⟨k, hkm, hkT, by rw [hd k hkm]; exact hk,
      fun j hjk => by rw [hd j (lt_trans hjk hkm)]; exact hj j hjk⟩

/-! ### Measurability -/

/-- A set that is determined by a map with measurable fibers into a finite type is measurable. -/
theorem measurableSet_of_det {X : Type*} [Finite X] (g : Ω → X)
    (hg : ∀ x, MeasurableSet {w | g w = x}) (S : Set Ω)
    (hS : ∀ w w', g w = g w' → w ∈ S → w' ∈ S) : MeasurableSet S := by
  have : S = ⋃ x ∈ {x | ∃ w ∈ S, g w = x}, {w | g w = x} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hw
      exact ⟨g w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨w', hw', hx⟩, hwx⟩
      exact hS w' w (hx.trans hwx.symm) hw'
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun x _ => hg x)

/-- A function that is determined by a map with measurable fibers into a finite type is
measurable. -/
theorem measurable_of_det {X : Type*} [Finite X] (g : Ω → X)
    (hg : ∀ x, MeasurableSet {w | g w = x}) (f : Ω → ℝ)
    (hf : ∀ w w', g w = g w' → f w = f w') : Measurable f := by
  intro s _
  refine measurableSet_of_det g hg _ (fun w w' h hw => ?_)
  simp only [Set.mem_preimage] at *
  rwa [← hf w w' h]

/-- The decisions after `0, …, T` queries. -/
def decVec (P : Procedure Ω) (T : ℕ) (o : ℕ → Obs2) (w : Ω) : Fin (T + 1) → Option Ens2 :=
  fun j => P.dec j o w

theorem decVec_meas (P : Procedure Ω) (T : ℕ) (o : ℕ → Obs2) (x : Fin (T + 1) → Option Ens2) :
    MeasurableSet {w | decVec P T o w = x} := by
  have : {w | decVec P T o w = x} = ⋂ j : Fin (T + 1), {w | P.dec j o w = x j} := by
    ext w
    simp [decVec, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun j => P.meas _ _ _

theorem decVec_eq (P : Procedure Ω) {T : ℕ} {o : ℕ → Obs2} {w w' : Ω}
    (h : decVec P T o w = decVec P T o w') : ∀ j ≤ T, P.dec j o w = P.dec j o w' := by
  intro j hj
  have := congrFun h ⟨j, Nat.lt_succ_of_le hj⟩
  simpa [decVec] using this

theorem measurableSet_Em (P : Procedure Ω) (T m : ℕ) (o : ℕ → Obs2) :
    MeasurableSet {w | P.Em T m o w} := by
  refine measurableSet_of_det (decVec P T o) (decVec_meas P T o) _ (fun w w' h hw => ?_)
  have h' := decVec_eq P h
  simp only [Set.mem_setOf_eq, Procedure.Em] at *
  rwa [← M_congr P h', ← ehat_congr P h']

theorem measurable_Ctot (P : Procedure Ω) (T : ℕ) (o : ℕ → Obs2) :
    Measurable (fun w => P.Ctot T o w) := by
  refine measurable_of_det (decVec P T o) (decVec_meas P T o) _ (fun w w' h => ?_)
  have h' := decVec_eq P h
  simp only [Procedure.Ctot]
  rw [← M_congr P h', ← ehat_congr P h']

/-! ### Instances and the hard instance -/

theorem obsSeq_lt {T : ℕ} (inst : Fin T → Obs2) (σ : Equiv.Perm (Fin T)) {t : ℕ} (ht : t < T) :
    obsSeq inst σ t = inst (σ ⟨t, ht⟩) := by
  simp [obsSeq, ht]

theorem sum_obsSeq {T : ℕ} (inst : Fin T → Obs2) (σ : Equiv.Perm (Fin T)) (f : Obs2 → ℝ) :
    ∑ t ∈ Finset.range T, f (obsSeq inst σ t) = ∑ q, f (inst q) := by
  rw [Finset.sum_range (fun t => f (obsSeq inst σ t))]
  simp only [obsSeq, Fin.is_lt, dif_pos, Fin.eta]
  exact Equiv.sum_comp σ (fun q => f (inst q))

theorem agree_nonneg (e : Ens2) (o : Obs2) : 0 ≤ agree e o := by
  cases e with
  | triv => simp [agree]
  | cand =>
    simp only [agree]
    split
    · exact zero_le_one
    · split_ifs <;> norm_num

theorem agree_cand_01 (o : Obs2) : agree Ens2.cand o = 0 ∨ agree Ens2.cand o = 1 := by
  simp only [agree]
  split
  · exact Or.inr rfl
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem cost_nonneg_obsSeq {T : ℕ} {inst : Fin T → Obs2} (hv : ValidInst inst)
    (σ : Equiv.Perm (Fin T)) (e : Ens2) (t : ℕ) : 0 ≤ cost e (obsSeq inst σ t) := by
  have hv' : 0 ≤ (obsSeq inst σ t).c0 ∧ 0 ≤ (obsSeq inst σ t).c1 := by
    unfold obsSeq
    split_ifs with ht
    · exact hv _
    · exact ⟨le_rfl, le_rfl⟩
  cases e with
  | triv => simpa [cost] using hv'.1
  | cand =>
    simp only [cost]
    split_ifs
    · linarith [hv'.1, hv'.2]
    · linarith [hv'.2]

theorem call_nonneg_obsSeq {T : ℕ} {inst : Fin T → Obs2} (hv : ValidInst inst)
    (σ : Equiv.Perm (Fin T)) (t : ℕ) : 0 ≤ call (obsSeq inst σ t) := by
  have hv' : 0 ≤ (obsSeq inst σ t).c0 ∧ 0 ≤ (obsSeq inst σ t).c1 := by
    unfold obsSeq
    split_ifs with ht
    · exact hv _
    · exact ⟨le_rfl, le_rfl⟩
  simp only [call]
  linarith [hv'.1, hv'.2]

theorem agree_cand_hard (T N : ℕ) (c : ℝ) (q : Fin T) :
    agree Ens2.cand (hardInst T N c q) = if q.val < N then 1 else 0 := by
  simp only [agree, hardInst]
  by_cases h : N ≤ q.val
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem cost_cand_hard (T N : ℕ) (c : ℝ) (q : Fin T) : cost Ens2.cand (hardInst T N c q) = 0 := by
  simp [cost, hardInst]

theorem cost_triv_hard (T N : ℕ) (c : ℝ) (q : Fin T) : cost Ens2.triv (hardInst T N c q) = c := by
  simp [cost, hardInst]

theorem call_hard (T N : ℕ) (c : ℝ) (q : Fin T) : call (hardInst T N c q) = c := by
  simp [call, hardInst]

theorem valid_hard (T N : ℕ) {c : ℝ} (hc : 0 ≤ c) : ValidInst (hardInst T N c) :=
  fun _ => ⟨hc, le_rfl⟩

/-- The candidate model agrees with the benchmark model on `N` queries. -/
theorem sum_agree_cand_hard {T N : ℕ} (c : ℝ) (hN : N ≤ T) :
    ∑ q : Fin T, agree Ens2.cand (hardInst T N c q) = N := by
  simp only [agree_cand_hard]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < N then (1 : ℝ) else 0) T]
  rw [← Finset.sum_range_add_sum_Ico _ hN]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl (fun i hi => if_neg (not_lt.mpr (Finset.mem_Ico.mp hi).1))]
  simp

theorem sum_factorial_eq {T : ℕ} :
    ∑ _σ : Equiv.Perm (Fin T), (1 : ℝ) = T.factorial := by
  simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem probE_nonneg {T : ℕ} (ν : Measure Ω) (S : Equiv.Perm (Fin T) → Ω → Prop) :
    0 ≤ prob ν S := by
  unfold prob
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) (Nat.cast_nonneg _)

theorem probE_le_one {T : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (S : Equiv.Perm (Fin T) → Ω → Prop) : prob ν S ≤ 1 := by
  unfold prob
  have hfac : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  rw [div_le_one hfac, ← sum_factorial_eq]
  exact Finset.sum_le_sum (fun _ _ => measureReal_le_one)

/-! ### Consequences of the standing assumptions -/

theorem Np_gt (α Δ : ℝ) (T : ℕ) : (α + 2 * Δ) * T - 1 < (Nplus α Δ T : ℝ) := by
  have := Nat.lt_floor_add_one ((α + 2 * Δ) * T)
  simp only [Nplus]
  linarith

theorem Nm_gt (α Δ : ℝ) (T : ℕ) : (α - 2 * Δ) * T - 1 < (Nminus α Δ T : ℝ) := by
  have := Nat.lt_floor_add_one ((α - 2 * Δ) * T)
  simp only [Nminus]
  linarith

section Hyp

variable {α Δ : ℝ} {T m : ℕ}

theorem hyp_T_pos (h : A5Hyp α Δ T m) : (0 : ℝ) < T := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le_m
  have h2 := h.m_le
  rcases Nat.eq_zero_or_pos T with hT | hT
  · rw [hT, Nat.cast_zero, mul_zero] at h2
    linarith
  · exact_mod_cast hT

theorem hyp_Δ_le_α8 (h : A5Hyp α Δ T m) : Δ ≤ α / 8 := h.Δ_le.trans (min_le_left _ _)

theorem hyp_Δ_le_α6 (h : A5Hyp α Δ T m) : Δ ≤ (1 - α) / 6 := h.Δ_le.trans (min_le_right _ _)

theorem hyp_two_le (h : A5Hyp α Δ T m) : 2 ≤ Δ * T := by
  have := h.two_div_T
  rw [div_le_iff₀ (hyp_T_pos h)] at this
  linarith

theorem hyp_m_lt_T (h : A5Hyp α Δ T m) : m < T := by
  have h1 := h.m_le
  have h2 := hyp_Δ_le_α8 h
  have h3 := hyp_T_pos h
  have h4 := h.α_lt_one
  have : (m : ℝ) < T := by nlinarith
  exact_mod_cast this

theorem hyp_m_le_T (h : A5Hyp α Δ T m) : m ≤ T := (hyp_m_lt_T h).le

theorem hyp_Np_le (h : A5Hyp α Δ T m) : (Nplus α Δ T : ℝ) ≤ (α + 2 * Δ) * T := by
  have := h.Δ_pos
  have := h.α_pos
  exact Nat.floor_le (by have := hyp_T_pos h; positivity)

theorem hyp_Nm_le (h : A5Hyp α Δ T m) : (Nminus α Δ T : ℝ) ≤ (α - 2 * Δ) * T := by
  have := hyp_Δ_le_α8 h
  have := h.α_pos
  have := hyp_T_pos h
  exact Nat.floor_le (by nlinarith)

theorem hyp_Np_le_T (h : A5Hyp α Δ T m) : Nplus α Δ T ≤ T := by
  have h1 := hyp_Np_le h
  have h2 := hyp_Δ_le_α6 h
  have h3 := hyp_T_pos h
  have h4 := h.α_lt_one
  have : (Nplus α Δ T : ℝ) ≤ T := by nlinarith
  exact_mod_cast this

theorem hyp_Nm_le_Np (h : A5Hyp α Δ T m) : Nminus α Δ T ≤ Nplus α Δ T := by
  apply Nat.floor_le_floor
  have := h.Δ_pos
  have := hyp_T_pos h
  nlinarith

theorem hyp_Nm_le_T (h : A5Hyp α Δ T m) : Nminus α Δ T ≤ T :=
  (hyp_Nm_le_Np h).trans (hyp_Np_le_T h)

/-- The conditional success probabilities `p_s^± = (N_± - v)/(T - s)` of Lemma A.5(4) satisfy
`α/2 ≤ p_s^- ≤ p_s^+ ≤ (1 + α)/2` and `p_s^+ - p_s^- ≤ 6Δ`. -/
theorem hyp_pm_bounds (h : A5Hyp α Δ T m) {s v : ℕ} (hs : s < m) (hv : v ≤ s) :
    α / 2 ≤ ((Nminus α Δ T : ℝ) - v) / ((T : ℝ) - s) ∧
    ((Nminus α Δ T : ℝ) - v) / ((T : ℝ) - s) ≤ ((Nplus α Δ T : ℝ) - v) / ((T : ℝ) - s) ∧
    ((Nplus α Δ T : ℝ) - v) / ((T : ℝ) - s) ≤ (1 + α) / 2 ∧
    ((Nplus α Δ T : ℝ) - v) / ((T : ℝ) - s) - ((Nminus α Δ T : ℝ) - v) / ((T : ℝ) - s)
      ≤ 6 * Δ := by
  have hT := hyp_T_pos h
  have hΔ8 := hyp_Δ_le_α8 h
  have hΔ6 := hyp_Δ_le_α6 h
  have h2 := hyp_two_le h
  have hα0 := h.α_pos
  have hα1 := h.α_lt_one
  have hΔ0 := h.Δ_pos
  have hmle := h.m_le
  have hs' : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
  have hv' : (v : ℝ) ≤ s := by exact_mod_cast hv
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hNpl := hyp_Np_le h
  have hNpg := Np_gt α Δ T
  have hNml := hyp_Nm_le h
  have hNmg := Nm_gt α Δ T
  have hNmp : (Nminus α Δ T : ℝ) ≤ Nplus α Δ T := by exact_mod_cast hyp_Nm_le_Np h
  have hsT : (s : ℝ) ≤ Δ * T - 1 := by linarith
  have hTs : 0 < (T : ℝ) - s := by nlinarith
  have hΔT : 0 ≤ Δ * T := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hTs]
    nlinarith
  · exact div_le_div_of_nonneg_right (by linarith) hTs.le
  · rw [div_le_iff₀ hTs]
    have e1 : 0 ≤ (1 + α) * (Δ * T - s) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ T * (1 - α - 6 * Δ) := mul_nonneg hT.le (by linarith)
    have e3 : 0 ≤ (Δ * T) * (1 - α) := mul_nonneg hΔT (by linarith)
    nlinarith
  · rw [← sub_div, div_le_iff₀ hTs]
    have e1 : 0 ≤ Δ * (Δ * T - 1 - s) := mul_nonneg hΔ0.le (by linarith)
    have e2 : 0 ≤ (Δ * T) * (1 / 8 - Δ) := mul_nonneg hΔT (by linarith)
    nlinarith

/-- The hypothesis `hpos` of `urnLaw_KL_le` for the urn `N_-`. -/
theorem hyp_hpos (h : A5Hyp α Δ T m) :
    ∀ s < m, ∀ v ≤ s, 0 < ((Nminus α Δ T : ℝ) - v) / ((T : ℝ) - s) ∧
      ((Nminus α Δ T : ℝ) - v) / ((T : ℝ) - s) < 1 := by
  intro s hs v hv
  obtain ⟨h1, h2, h3, _⟩ := hyp_pm_bounds h hs hv
  have := h.α_pos
  have := h.α_lt_one
  constructor <;> linarith

end Hyp

/-- `q(1 - q) ≥ α(1 - α)/4` for `q ∈ [α/2, (1 + α)/2]`. -/
theorem q_one_sub_q {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h1 : α / 2 ≤ q)
    (h2 : q ≤ (1 + α) / 2) : α * (1 - α) / 4 ≤ q * (1 - q) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg hα0.le (sub_nonneg.mpr h2), mul_nonneg (sub_nonneg.mpr hα1.le) (sub_nonneg.mpr h1)]

/-! ### The law of the first `m` agreement indicators -/

/-- `Pr^{(m)}` is the law of the first `m` draws without replacement from an urn with `N` agreements
among `T` queries. -/
theorem zLaw_eq_urnLaw {T N m : ℕ} (hmT : m ≤ T) (hN : N ≤ T) : zLaw T N m = urnLaw m N T := by
  funext z
  have hx : (Finset.univ.filter (fun q : Fin T => decide (q.val < N) = true)).card = N := by
    have : Finset.univ.filter (fun q : Fin T => decide (q.val < N) = true)
        = Finset.univ.filter (fun q : Fin T => q.val < N) := by
      ext q; simp
    rw [this]
    have := sum_agree_cand_hard (T := T) (N := N) 1 hN
    simp only [agree_cand_hard] at this
    rw [Finset.sum_boole] at this
    exact_mod_cast this
  have key := urnProb_eq (fun q : Fin T => decide (q.val < N)) (extWord z) m hmT
  rw [hx] at key
  unfold zLaw uprob urnLaw
  rw [← key]
  congr 3
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hk t ht
    have := hk ⟨t, ht⟩
    simp only at this
    rw [obsSeq_lt _ σ (lt_of_lt_of_le ht hmT), agree_cand_hard] at this
    simp only [extWord, dif_pos ht]
    by_cases h1 : (σ ⟨t, lt_of_lt_of_le ht hmT⟩).val < N <;> by_cases h2 : z ⟨t, ht⟩ <;> simp_all
  · intro hk k
    have := hk k.val k.isLt
    rw [obsSeq_lt _ σ (lt_of_lt_of_le k.isLt hmT), agree_cand_hard]
    simp only [extWord, dif_pos k.isLt, Fin.eta] at this
    by_cases h1 : (σ ⟨k.val, lt_of_lt_of_le k.isLt hmT⟩).val < N <;> by_cases h2 : z k <;> simp_all

/-- The observed data `o_z` of the first `m` queries of the hard instance when the agreement
indicators are `z`. -/
def oz (m : ℕ) (cmax : ℝ) (z : Fin m → Bool) (t : ℕ) : Obs2 :=
  if h : t < m then ⟨some false, some (!(z ⟨t, h⟩)), cmax, 0⟩ else default

/-- The first `m` agreement indicators of `e` under the order `σ`. -/
noncomputable def zOf (T N m : ℕ) (σ : Equiv.Perm (Fin T)) : Fin m → Bool :=
  fun k => decide (agree Ens2.cand (obsSeq (hardInst T N 1) σ k) = 1)

theorem obsSeq_hard_eq_oz {T N m : ℕ} (hmT : m ≤ T) (cmax : ℝ) (σ : Equiv.Perm (Fin T)) (t : ℕ)
    (ht : t < m) : obsSeq (hardInst T N cmax) σ t = oz m cmax (zOf T N m σ) t := by
  have htT : t < T := lt_of_lt_of_le ht hmT
  simp only [oz, dif_pos ht, zOf]
  rw [obsSeq_lt _ σ htT, obsSeq_lt _ σ htT, agree_cand_hard]
  simp only [hardInst]
  by_cases h1 : (σ ⟨t, htT⟩).val < N
  · simp [h1, Nat.not_le.mpr h1]
  · simp [h1, Nat.le_of_not_lt h1]

theorem zLaw_eq_card {T N m : ℕ} (z : Fin m → Bool) :
    zLaw T N m z = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) => zOf T N m σ = z)).card : ℝ)
      / T.factorial := by
  unfold zLaw uprob
  congr 3
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [funext_iff]
  apply forall_congr'
  intro k
  simp only [zOf]
  rcases agree_cand_01 (obsSeq (hardInst T N 1) σ k) with h | h <;> rw [h] <;> cases z k <;> simp

/-- The probability of `E_m` is the expectation of `φ(z) = ν(E_m(o_z, ·))` under `Pr^{(m)}`. -/
theorem prob_Em_eq {T N m : ℕ} (hmT : m ≤ T) (P : Procedure Ω) (ν : Measure Ω) (cmax : ℝ) :
    prob ν (fun σ w => P.Em T m (obsSeq (hardInst T N cmax) σ) w)
      = ∑ z, zLaw T N m z * ν.real {w | P.Em T m (oz m cmax z) w} := by
  unfold prob
  have h1 : ∀ σ, ν.real {w | P.Em T m (obsSeq (hardInst T N cmax) σ) w}
      = ν.real {w | P.Em T m (oz m cmax (zOf T N m σ)) w} := by
    intro σ
    congr 1
    ext w
    simp only [Set.mem_setOf_eq]
    exact Em_congr P (fun t ht => obsSeq_hard_eq_oz hmT cmax σ t ht)
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ)]
  rw [← Finset.sum_fiberwise' Finset.univ (zOf T N m)
    (fun z => ν.real {w | P.Em T m (oz m cmax z) w})]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_const, nsmul_eq_mul, zLaw_eq_card]
  ring

end FiniteAux

open FiniteAux

/-- **Lemma A.5(1).** On `I_+`, `e` is feasible with margin `Δ`, costs nothing and is the unique
cheapest feasible ensemble, and the instance is separated with margin `Δ` (the trivial ensemble
costs `Δ c_max` more per query); `c_max` is the largest full-observation cost. On `I_-`, `e` is
infeasible and the trivial ensemble is feasible. -/
theorem lemmaA5_1 {α Δ cmax : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (hc : 0 < cmax) :
    let Ip := hardInst T (Nplus α Δ T) cmax
    let Im := hardInst T (Nminus α Δ T) cmax
    (∀ q, call (Ip q) = cmax ∧ call (Im q) = cmax) ∧
    α + Δ ≤ aBar Ip Ens2.cand ∧ cBar Ip Ens2.cand = 0 ∧
    (∀ e, α ≤ aBar Ip e → e ≠ Ens2.cand → cBar Ip Ens2.cand < cBar Ip e) ∧
    cBar Ip Ens2.cand + Δ * cmax ≤ cBar Ip Ens2.triv ∧
    aBar Im Ens2.cand < α ∧ α ≤ aBar Im Ens2.triv := by
  intro Ip Im
  have hT := hyp_T_pos h
  have hΔ8 := hyp_Δ_le_α8 h
  have hΔ6 := hyp_Δ_le_α6 h
  have h2 := hyp_two_le h
  have hα0 := h.α_pos
  have hα1 := h.α_lt_one
  have hΔ0 := h.Δ_pos
  have hcB_cand : cBar Ip Ens2.cand = 0 := by
    simp [cBar, Ip, cost_cand_hard]
  have hcB_triv : cBar Ip Ens2.triv = cmax := by
    simp only [cBar, Ip, cost_triv_hard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have haB_triv : aBar Im Ens2.triv = 1 := by
    simp only [aBar, agree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp
  refine ⟨fun q => ⟨call_hard _ _ _ _, call_hard _ _ _ _⟩, ?_, hcB_cand, ?_, ?_, ?_, ?_⟩
  · simp only [aBar, Ip, sum_agree_cand_hard cmax (hyp_Np_le_T h)]
    rw [le_div_iff₀ hT]
    have := Np_gt α Δ T
    nlinarith
  · intro e _ he
    cases e with
    | triv => rw [hcB_cand, hcB_triv]; exact hc
    | cand => exact absurd rfl he
  · rw [hcB_cand, hcB_triv]
    nlinarith
  · simp only [aBar, Im, sum_agree_cand_hard cmax (hyp_Nm_le_T h)]
    rw [div_lt_iff₀ hT]
    have := hyp_Nm_le h
    nlinarith
  · rw [haB_triv]
    exact hα1.le

/-- **Lemma A.5(2).** A uniformly `δ`-safe procedure deploys `e` after fewer than `m` queries on
`I_-` with probability at most `δ`. -/
theorem lemmaA5_2 {α Δ δ cmax : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (hc : 0 ≤ cmax)
    (P : Procedure Ω) (ν : Measure Ω) [IsProbabilityMeasure ν] (hsafe : UniformlySafe P ν T α δ) :
    prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nminus α Δ T) cmax) σ) w) ≤ δ := by
  set Im := hardInst T (Nminus α Δ T) cmax with hIm
  have hT := hyp_T_pos h
  have hs := hsafe Im (valid_hard T _ hc)
  -- on `E_m`, the agreement is below `α`, so that `E_m` and the safe event are disjoint
  have key : ∀ σ, ν.real {w | P.Em T m (obsSeq Im σ) w}
      + ν.real {w | α ≤ P.Agr T (obsSeq Im σ) w} ≤ 1 := by
    intro σ
    have hsub : {w | α ≤ P.Agr T (obsSeq Im σ) w} ⊆ {w | P.Em T m (obsSeq Im σ) w}ᶜ := by
      intro w hw hE
      simp only [Set.mem_setOf_eq] at hw hE
      obtain ⟨hM, he⟩ := hE
      have hlt : P.Agr T (obsSeq Im σ) w < α := by
        unfold Procedure.Agr
        rw [he, div_lt_iff₀ hT]
        have hS : ∑ t ∈ Finset.Ico (P.M T (obsSeq Im σ) w) T, agree Ens2.cand (obsSeq Im σ t)
            ≤ Nminus α Δ T := by
          calc _ ≤ ∑ t ∈ Finset.range T, agree Ens2.cand (obsSeq Im σ t) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro t ht
                  simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
                  exact ht.2
                · intro t _ _
                  exact agree_nonneg _ _
            _ = _ := by
                rw [sum_obsSeq]
                exact sum_agree_cand_hard cmax (hyp_Nm_le_T h)
        have hM' : (P.M T (obsSeq Im σ) w : ℝ) < m := by exact_mod_cast hM
        have := hyp_Nm_le h
        have := h.m_le
        have := h.Δ_pos
        nlinarith
      linarith
    have := measureReal_mono hsub (μ := ν)
    rw [probReal_compl_eq_one_sub (measurableSet_Em P T m _)] at this
    linarith
  unfold prob at hs ⊢
  have hfac : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => key σ)
  rw [Finset.sum_add_distrib, sum_factorial_eq] at hsum
  rw [le_div_iff₀ hfac] at hs
  rw [div_le_iff₀ hfac]
  linarith

/-- **Lemma A.5(3).** On `I_+`, the regret is at least `c_max m` outside `E_m`. -/
theorem lemmaA5_3 {α Δ cmax : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (hc : 0 ≤ cmax)
    (P : Procedure Ω) (σ : Equiv.Perm (Fin T)) (w : Ω)
    (hE : ¬ P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w) :
    cmax * m ≤ P.Ctot T (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w
      - T * cBar (hardInst T (Nplus α Δ T) cmax) Ens2.cand := by
  set Ip := hardInst T (Nplus α Δ T) cmax with hIp
  have hcB : cBar Ip Ens2.cand = 0 := by simp [cBar, Ip, cost_cand_hard]
  rw [hcB, mul_zero, sub_zero]
  set o := obsSeq Ip σ with ho
  have hMT : P.M T o w ≤ T := M_le P T o w
  have hcall : ∀ t ∈ Finset.range (P.M T o w), call (o t) = cmax := by
    intro t ht
    simp only [Finset.mem_range] at ht
    rw [ho, obsSeq_lt Ip σ (by omega)]
    exact call_hard _ _ _ _
  have hmT : (m : ℝ) ≤ T := by exact_mod_cast hyp_m_le_T h
  unfold Procedure.Ctot
  rw [Finset.sum_congr rfl hcall]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  cases he : P.ehat T o w with
  | cand =>
    -- outside `E_m`, a procedure that deploys `e` has explored at least `m` queries
    have hMm : m ≤ P.M T o w := by
      by_contra hlt
      exact hE ⟨Nat.lt_of_not_le hlt, he⟩
    have hsum : 0 ≤ ∑ t ∈ Finset.Ico (P.M T o w) T, cost Ens2.cand (o t) :=
      Finset.sum_nonneg (fun t _ => cost_nonneg_obsSeq (valid_hard T _ hc) σ _ t)
    have : (m : ℝ) ≤ P.M T o w := by exact_mod_cast hMm
    nlinarith
  | triv =>
    -- a procedure that deploys the trivial ensemble pays `c_max` on every query
    have hcost : ∀ t ∈ Finset.Ico (P.M T o w) T, cost Ens2.triv (o t) = cmax := by
      intro t ht
      simp only [Finset.mem_Ico] at ht
      rw [ho, obsSeq_lt Ip σ ht.2]
      exact cost_triv_hard _ _ _ _
    rw [Finset.sum_congr rfl hcost]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub hMT]
    nlinarith

/-- **Lemma A.5(4).** `KL(Pr_+^{(m)} ‖ Pr_-^{(m)}) ≤ Λ_α m Δ²`. -/
theorem lemmaA5_4 {α Δ : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) :
    KLf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) ≤ LambdaAlpha α * m * Δ ^ 2 := by
  rw [zLaw_eq_urnLaw (hyp_m_le_T h) (hyp_Np_le_T h), zLaw_eq_urnLaw (hyp_m_le_T h) (hyp_Nm_le_T h)]
  have hα0 := h.α_pos
  have hα1 := h.α_lt_one
  have hΔ0 := h.Δ_pos
  have hkey := urnLaw_KL_le (Np := Nplus α Δ T) (Nm := Nminus α Δ T)
    (B := LambdaAlpha α * Δ ^ 2) (hyp_m_lt_T h) (hyp_hpos h) ?_ ?_
  · calc _ ≤ (m : ℝ) * (LambdaAlpha α * Δ ^ 2) := hkey
      _ = LambdaAlpha α * m * Δ ^ 2 := by ring
  · intro s hs v hv
    obtain ⟨h1, h2, h3, _⟩ := hyp_pm_bounds h hs hv
    constructor <;> linarith
  · intro s hs v hv
    obtain ⟨h1, h2, h3, h4⟩ := hyp_pm_bounds h hs hv
    set q := ((Nminus α Δ T : ℝ) - v) / ((T : ℝ) - s)
    set p := ((Nplus α Δ T : ℝ) - v) / ((T : ℝ) - s)
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have hqq := q_one_sub_q hα0 hα1 h1 (h2.trans h3)
    calc klB p q ≤ (p - q) ^ 2 / (q * (1 - q)) := klB_le_chi2 (by linarith) (by linarith) hq0 hq1
      _ ≤ (6 * Δ) ^ 2 / (α * (1 - α) / 4) := by
          apply div_le_div₀ (by positivity) _ (by nlinarith) hqq
          nlinarith
      _ = LambdaAlpha α * Δ ^ 2 := by
          unfold LambdaAlpha
          have : α * (1 - α) ≠ 0 := by nlinarith
          field_simp
          ring

/-- The laws `Pr_±^{(m)}` are probability distributions, and `Pr_-^{(m)}` is positive. -/
theorem zLaw_prob {α Δ : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) :
    (∀ z, 0 ≤ zLaw T (Nplus α Δ T) m z) ∧ ∑ z, zLaw T (Nplus α Δ T) m z = 1 ∧
    (∀ z, 0 < zLaw T (Nminus α Δ T) m z) ∧ ∑ z, zLaw T (Nminus α Δ T) m z = 1 := by
  rw [zLaw_eq_urnLaw (hyp_m_le_T h) (hyp_Np_le_T h), zLaw_eq_urnLaw (hyp_m_le_T h) (hyp_Nm_le_T h)]
  obtain ⟨hp1, hp2⟩ := urnLaw_prob (m := m) (hyp_m_le_T h) (hyp_Np_le_T h)
  obtain ⟨_, hm2⟩ := urnLaw_prob (m := m) (hyp_m_le_T h) (hyp_Nm_le_T h)
  exact ⟨hp1, hp2, urnLaw_pos (hyp_hpos h), hm2⟩

/-- **Lemma A.5(5), measurability.** The probability of `E_m` under `I_±` is the expectation of one
randomized test `φ` of the first `m` agreement indicators under `Pr_±^{(m)}`. -/
theorem lemmaA5_5_test {α Δ cmax : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (P : Procedure Ω)
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∃ φ : (Fin m → Bool) → ℝ, (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w)
        = ∑ z, zLaw T (Nplus α Δ T) m z * φ z ∧
      prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nminus α Δ T) cmax) σ) w)
        = ∑ z, zLaw T (Nminus α Δ T) m z * φ z := by
  have hmT := hyp_m_le_T h
  refine ⟨fun z => ν.real {w | P.Em T m (oz m cmax z) w},
    fun z => ⟨measureReal_nonneg, measureReal_le_one⟩, ?_, ?_⟩
  · exact prob_Em_eq hmT P ν cmax
  · exact prob_Em_eq hmT P ν cmax

/-- **Lemma A.5(5).** `Pr_+(E_m) ≤ Pr_-(E_m) + TV(Pr_+^{(m)}, Pr_-^{(m)})` and
`KL(Pr_+^{(m)} ‖ Pr_-^{(m)}) ≥ kl(Pr_+(E_m), Pr_-(E_m))`. -/
theorem lemmaA5_5 {α Δ cmax : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (P : Procedure Ω)
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    let pp := prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w)
    let pm := prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nminus α Δ T) cmax) σ) w)
    pp ≤ pm + TVf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) ∧
      klB pp pm ≤ KLf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) := by
  intro pp pm
  obtain ⟨φ, hφ, hpp, hpm⟩ := lemmaA5_5_test (cmax := cmax) h P ν
  obtain ⟨hP0, hP1, hQ0, hQ1⟩ := zLaw_prob h
  simp only [pp, pm]
  rw [hpp, hpm]
  exact ⟨test_le_add_TVf _ _ φ hφ, klB_le_KLf _ _ φ hP0 hP1 hQ0 hQ1 hφ⟩

/-! ## Theorems 4 and 5 -/

/-- The regret `Reg = C_tot - T c(e⋆)` on the instance `I_+` with margin `Δ`, where `e⋆ = e`. -/
noncomputable def regPlus (P : Procedure Ω) (α Δ cmax : ℝ) (T : ℕ) (σ : Equiv.Perm (Fin T))
    (w : Ω) : ℝ :=
  P.Ctot T (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w
    - T * cBar (hardInst T (Nplus α Δ T) cmax) Ens2.cand

namespace FiniteAux

/-- On `I_+`, the regret is the total cost of the procedure, which lies in `[0, T c_max]`. -/
theorem regPlus_bounds {α Δ cmax : ℝ} {T : ℕ} (hc : 0 ≤ cmax) (P : Procedure Ω)
    (σ : Equiv.Perm (Fin T)) (w : Ω) :
    0 ≤ regPlus P α Δ cmax T σ w ∧ regPlus P α Δ cmax T σ w ≤ T * cmax := by
  unfold regPlus
  have hcB : cBar (hardInst T (Nplus α Δ T) cmax) Ens2.cand = 0 := by simp [cBar, cost_cand_hard]
  rw [hcB, mul_zero, sub_zero]
  set o := obsSeq (hardInst T (Nplus α Δ T) cmax) σ with ho
  have hMT := M_le P T o w
  unfold Procedure.Ctot
  constructor
  · apply add_nonneg
    · exact Finset.sum_nonneg (fun t _ => call_nonneg_obsSeq (valid_hard T _ hc) σ t)
    · exact Finset.sum_nonneg (fun t _ => cost_nonneg_obsSeq (valid_hard T _ hc) σ _ t)
  · have h1 : ∑ t ∈ Finset.range (P.M T o w), call (o t)
        ≤ ∑ t ∈ Finset.range (P.M T o w), cmax := by
      apply Finset.sum_le_sum
      intro t ht
      simp only [Finset.mem_range] at ht
      rw [ho, obsSeq_lt _ σ (by omega), call_hard]
    have h2 : ∑ t ∈ Finset.Ico (P.M T o w) T, cost (P.ehat T o w) (o t)
        ≤ ∑ t ∈ Finset.Ico (P.M T o w) T, cmax := by
      apply Finset.sum_le_sum
      intro t ht
      simp only [Finset.mem_Ico] at ht
      rw [ho, obsSeq_lt _ σ ht.2]
      cases P.ehat T o w with
      | triv => rw [cost_triv_hard]
      | cand => rw [cost_cand_hard]; exact hc
    have h3 : ∑ t ∈ Finset.range (P.M T o w), cmax + ∑ t ∈ Finset.Ico (P.M T o w) T, cmax
        = T * cmax := by
      rw [Finset.sum_range_add_sum_Ico _ hMT]
      simp
    linarith

theorem integrable_regPlus {α Δ cmax : ℝ} {T : ℕ} (hc : 0 ≤ cmax) (P : Procedure Ω)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (σ : Equiv.Perm (Fin T)) :
    Integrable (fun w => regPlus P α Δ cmax T σ w) ν := by
  have hmeas : Measurable (fun w => regPlus P α Δ cmax T σ w) := by
    unfold regPlus
    exact (measurable_Ctot P T _).sub measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (T * cmax) (ae_of_all _ (fun w => ?_))
  obtain ⟨h1, h2⟩ := regPlus_bounds (α := α) (Δ := Δ) hc P σ w
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Markov's inequality with Lemma A.5(3): `E_+[Reg] ≥ c_max m Pr_+(E_m^c)`. -/
theorem expect_ge {α Δ cmax : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (hc : 0 ≤ cmax)
    (P : Procedure Ω) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    cmax * m * (1 - prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w))
      ≤ expect ν (regPlus P α Δ cmax T) := by
  have hfac : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have hcm : 0 ≤ cmax * m := by positivity
  have key : ∀ σ, cmax * m *
      (1 - ν.real {w | P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w})
      ≤ ∫ w, regPlus P α Δ cmax T σ w ∂ν := by
    intro σ
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (fun w => (regPlus_bounds (α := α) (Δ := Δ) hc P σ w).1))
      (integrable_regPlus hc P ν σ) (cmax * m)
    have hsub : {w | P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w}ᶜ
        ⊆ {w | cmax * m ≤ regPlus P α Δ cmax T σ w} := by
      intro w hw
      exact lemmaA5_3 h hc P σ w hw
    have h2 := measureReal_mono hsub (μ := ν)
    rw [probReal_compl_eq_one_sub (measurableSet_Em _ _ _ _)] at h2
    calc _ ≤ cmax * m * ν.real {w | cmax * m ≤ regPlus P α Δ cmax T σ w} :=
          mul_le_mul_of_nonneg_left h2 hcm
      _ ≤ _ := h1
  unfold expect prob
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => key σ)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_factorial_eq] at hsum
  rw [le_div_iff₀ hfac]
  calc _ = cmax * m * (T.factorial - ∑ σ : Equiv.Perm (Fin T),
        ν.real {w | P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w}) := by
          field_simp
    _ ≤ _ := hsum

/-- Lemma A.5(3) in probability: `Pr_+(Reg ≥ c) ≥ Pr_+(E_m^c)` for `c ≤ c_max m`. -/
theorem prob_reg_ge {α Δ cmax c : ℝ} {T m : ℕ} (h : A5Hyp α Δ T m) (hc : 0 ≤ cmax)
    (hcm : c ≤ cmax * m) (P : Procedure Ω) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    1 - prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w)
      ≤ prob ν (fun σ w => c ≤ regPlus P α Δ cmax T σ w) := by
  have hfac : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have key : ∀ σ, 1 - ν.real {w | P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w}
      ≤ ν.real {w | c ≤ regPlus P α Δ cmax T σ w} := by
    intro σ
    have hsub : {w | P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w}ᶜ
        ⊆ {w | c ≤ regPlus P α Δ cmax T σ w} := by
      intro w hw
      exact hcm.trans (lemmaA5_3 h hc P σ w hw)
    have h2 := measureReal_mono hsub (μ := ν)
    rwa [probReal_compl_eq_one_sub (measurableSet_Em _ _ _ _)] at h2
  unfold prob
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => key σ)
  rw [Finset.sum_sub_distrib, sum_factorial_eq] at hsum
  rw [le_div_iff₀ hfac]
  calc _ = ((T.factorial : ℝ) - ∑ σ : Equiv.Perm (Fin T),
        ν.real {w | P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w}) := by
          field_simp
    _ ≤ _ := hsum

end FiniteAux

/-- **Theorem 4** with the constants of Appendix A.5: for `0 < Δ ≤ min{Δ_α, 0.042 √(α(1-α))}` and
`T ≥ max{2/Δ, m/Δ}` with `m = ⌊log(1/δ)/(8 Λ_α Δ²)⌋`, every uniformly `δ`-safe procedure has
expected regret at least `c_max α(1-α) log(1/δ)/(9216 Δ²)` on the instance `I_+`, which is separated
with margin `Δ` by `lemmaA5_1`. -/
theorem theorem4 {α δ Δ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ : δ < 1 / 8)
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ min (DeltaAlpha α) (0.042 * Real.sqrt (α * (1 - α))))
    (hc : 0 < cmax) {T : ℕ}
    (hT2 : 2 / Δ ≤ (T : ℝ))
    (hTm : (⌊Real.log (1 / δ) / (8 * LambdaAlpha α * Δ ^ 2)⌋₊ : ℝ) / Δ ≤ T)
    (P : Procedure Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : UniformlySafe P ν T α δ) :
    cmax * (α * (1 - α) * Real.log (1 / δ) / (9216 * Δ ^ 2))
      ≤ expect ν (regPlus P α Δ cmax T) := by
  set L := Real.log (1 / δ) with hL
  set Λ := LambdaAlpha α with hΛ
  set x := L / (8 * Λ * Δ ^ 2) with hx
  set m := ⌊x⌋₊ with hm
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hΛpos : 0 < Λ := by rw [hΛ]; unfold LambdaAlpha; positivity
  -- `x ≥ log 8/(1152 · 0.042²) ≥ 1`, so that `m ≥ 1` and `m ≥ x/2`
  have hlog2 := Real.log_two_gt_d9
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hL8 : Real.log 8 < L := by
    rw [hL]
    apply Real.log_lt_log (by norm_num)
    rw [one_div, lt_inv_comm₀ (by norm_num) hδ0]
    linarith
  have hΔ' : Δ ≤ 0.042 * Real.sqrt (α * (1 - α)) := hΔ.trans (min_le_right _ _)
  have hΔsq : Δ ^ 2 ≤ 0.042 ^ 2 * (α * (1 - α)) := by
    have := pow_le_pow_left₀ hΔ0.le hΔ' 2
    rwa [mul_pow, Real.sq_sqrt hαα.le] at this
  have hΛΔ : Λ * Δ ^ 2 ≤ 144 * 0.042 ^ 2 := by
    rw [hΛ]
    unfold LambdaAlpha
    rw [div_mul_eq_mul_div, div_le_iff₀ hαα]
    nlinarith
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    nlinarith
  have hm1 : 1 ≤ m := Nat.one_le_floor_iff _ |>.mpr hx1
  have hmx : x / 2 ≤ m := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [← hm] at h1
    linarith
  have hmx' : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  -- the standing assumptions of Lemma A.5
  have hT : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT2
  have h : A5Hyp α Δ T m := {
    α_pos := hα0
    α_lt_one := hα1
    Δ_pos := hΔ0
    Δ_le := hΔ.trans (min_le_left _ _)
    one_le_m := hm1
    m_le := by
      rw [div_le_iff₀ hΔ0] at hTm
      linarith
    two_div_T := by
      rw [div_le_iff₀ hT]
      rw [div_le_iff₀ hΔ0] at hT2
      linarith }
  -- `KL ≤ Λ_α m Δ² ≤ log(1/δ)/8`
  have hKL : KLf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) ≤ L / 8 := by
    calc _ ≤ Λ * m * Δ ^ 2 := lemmaA5_4 h
      _ ≤ Λ * x * Δ ^ 2 := by gcongr
      _ = L / 8 := by
          rw [hx]
          field_simp
  have h5 := lemmaA5_5 (cmax := cmax) h P ν
  have h2 := lemmaA5_2 h hc.le P ν hsafe
  have hE := expect_ge h hc.le P ν
  set pp := prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w) with hpp_def
  set pm := prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nminus α Δ T) cmax) σ) w)
    with hpm_def
  have hpp0 : 0 ≤ pp := probE_nonneg _ _
  have hpp1 : pp ≤ 1 := probE_le_one _ _
  have hpm0 : 0 ≤ pm := probE_nonneg _ _
  -- `Pr_+(E_m) ≤ 3/4`: otherwise `kl(Pr_+(E_m), Pr_-(E_m)) ≥ (3/4) log(1/δ) - log 2 > log(1/δ)/8`
  have hpp : pp ≤ 3 / 4 := by
    by_contra hcon
    push Not at hcon
    rcases hpm0.lt_or_eq with hpm_pos | hpm_zero
    · have hkl := klB_ge hpp0 hpp1 hpm_pos (by linarith)
      have hlog : L ≤ Real.log (1 / pm) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le hpm_pos h2)
      have hkl2 : klB pp pm ≤ L / 8 := h5.2.trans hKL
      nlinarith
    · -- if `Pr_-(E_m) = 0`, the test vanishes because `Pr_-^{(m)}` is positive, so `Pr_+(E_m) = 0`
      obtain ⟨φ, hφ, hppφ, hpmφ⟩ := lemmaA5_5_test (cmax := cmax) h P ν
      obtain ⟨_, _, hQ0, _⟩ := zLaw_prob h
      have hsum0 : ∑ z, zLaw T (Nminus α Δ T) m z * φ z = 0 := by
        rw [← hpmφ]
        exact hpm_zero.symm
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => mul_nonneg (hQ0 z).le (hφ z).1)).mp hsum0
      have hφ0 : ∀ z, φ z = 0 := by
        intro z
        rcases mul_eq_zero.mp (hall z (Finset.mem_univ z)) with h0 | h0
        · exact absurd h0 (hQ0 z).ne'
        · exact h0
      have : pp = 0 := by
        rw [hpp_def, hppφ]
        simp [hφ0]
      linarith
  -- Markov's inequality: `E_+[Reg] ≥ c_max m Pr_+(E_m^c) ≥ c_max m/4 ≥ c_max x/8`
  calc cmax * (α * (1 - α) * L / (9216 * Δ ^ 2)) = cmax * (x / 8) := by
        rw [hx, hΛ]
        unfold LambdaAlpha
        field_simp
        ring
    _ ≤ cmax * m * (1 - pp) := by
        have : x / 8 ≤ m * (1 - pp) := by nlinarith
        nlinarith
    _ ≤ _ := hE

/-- The constant `ψ_{α,δ}` of the proof of Theorem 5. -/
noncomputable def psi (α δ : ℝ) : ℝ :=
  min (DeltaAlpha α) ((2 * (1 / 4 - δ) ^ 2 / LambdaAlpha α) ^ ((1 : ℝ) / 3))

/-- **Theorem 5** with the constants of Appendix A.5: for `T ≥ (2/ψ)^{3/2}` and
`Δ = ψ T^{-1/3}`, every uniformly `δ`-safe procedure has regret at least `½ c_max ψ T^{2/3}` with
probability at least `3/4`, and expected regret at least `⅜ c_max ψ T^{2/3}`, on the instance
`I_+`. -/
theorem theorem5 {α δ cmax : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ : δ < 1 / 8)
    (hc : 0 < cmax) {T : ℕ} (hT1 : (2 / psi α δ) ^ ((3 : ℝ) / 2) ≤ (T : ℝ))
    (P : Procedure Ω) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hsafe : UniformlySafe P ν T α δ) :
    let Δ := psi α δ * (T : ℝ) ^ (-(1 : ℝ) / 3)
    3 / 4 ≤ prob ν (fun σ w => cmax * psi α δ * (T : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ regPlus P α Δ cmax T σ w)
      ∧ 3 / 8 * cmax * psi α δ * (T : ℝ) ^ ((2 : ℝ) / 3) ≤ expect ν (regPlus P α Δ cmax T) := by
  intro Δ
  set ψ := psi α δ with hψ
  set Λ := LambdaAlpha α with hΛ
  have hαα : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hΛpos : 0 < Λ := by rw [hΛ]; unfold LambdaAlpha; positivity
  have hDA : 0 < DeltaAlpha α := lt_min (by positivity) (by linarith)
  have hc3pos : 0 < 2 * (1 / 4 - δ) ^ 2 / Λ := by
    have : 0 < 1 / 4 - δ := by linarith
    positivity
  have hψpos : 0 < ψ := lt_min hDA (Real.rpow_pos_of_pos hc3pos _)
  have hψDA : ψ ≤ DeltaAlpha α := min_le_left _ _
  have hψc : ψ ≤ (2 * (1 / 4 - δ) ^ 2 / Λ) ^ ((1 : ℝ) / 3) := min_le_right _ _
  -- `ψ ≤ Δ_α ≤ α/8 ≤ 2`, so that `(2/ψ)^{3/2} ≥ 1` and hence `T ≥ 1`
  have hψ2 : ψ ≤ 2 := by
    have : DeltaAlpha α ≤ α / 8 := min_le_left _ _
    linarith
  have hT1' : 1 ≤ (T : ℝ) :=
    le_trans (Real.one_le_rpow ((one_le_div₀ hψpos).mpr hψ2) (by norm_num)) hT1
  have hT : 0 < (T : ℝ) := lt_of_lt_of_le one_pos hT1'
  -- `ΔT = ψ T^{2/3} ≥ 2` and `Δ ≤ ψ ≤ Δ_α`
  have hT23 : (T : ℝ) ^ (-(1 : ℝ) / 3) * T = (T : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add_one hT.ne']
    norm_num
  have hΔT : Δ * T = ψ * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    simp only [Δ]
    rw [mul_assoc, hT23]
  have hΔT2 : 2 ≤ Δ * T := by
    rw [hΔT]
    have : 2 / ψ ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : ((2 / ψ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ (T : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hT1 (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at h1
    rw [div_le_iff₀ hψpos] at this
    linarith
  have hΔpos : 0 < Δ := by
    simp only [Δ]
    exact mul_pos hψpos (Real.rpow_pos_of_pos hT _)
  have hΔle : Δ ≤ ψ := by
    have : (T : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT1' (by norm_num)
    simp only [Δ]
    nlinarith
  set m := ⌊Δ * T⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_floor_iff _ |>.mpr (by linarith)
  have hmle : (m : ℝ) ≤ Δ * T := Nat.floor_le (by positivity)
  have hmge : Δ * T / 2 ≤ m := by
    have := Nat.lt_floor_add_one (Δ * T)
    rw [← hm] at this
    linarith
  have h : A5Hyp α Δ T m := {
    α_pos := hα0
    α_lt_one := hα1
    Δ_pos := hΔpos
    Δ_le := hΔle.trans hψDA
    one_le_m := hm1
    m_le := hmle
    two_div_T := by
      rw [div_le_iff₀ hT]
      linarith }
  -- `KL ≤ Λ_α m Δ² ≤ Λ_α Δ³ T = Λ_α ψ³ ≤ 2(1/4 - δ)²`
  have hΔ3T : Δ ^ 3 * T = ψ ^ 3 := by
    simp only [Δ]
    rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hT.le]
    rw [show -(1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, hψ]
    field_simp
  have hψ3 : Λ * ψ ^ 3 ≤ 2 * (1 / 4 - δ) ^ 2 := by
    have h1 : ψ ^ 3 ≤ ((2 * (1 / 4 - δ) ^ 2 / Λ) ^ ((1 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ hψpos.le hψc 3
    rw [← Real.rpow_natCast ((2 * (1 / 4 - δ) ^ 2 / Λ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hc3pos.le, show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one, le_div_iff₀ hΛpos] at h1
    linarith
  have hKL : KLf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) ≤ 2 * (1 / 4 - δ) ^ 2 := by
    calc _ ≤ Λ * m * Δ ^ 2 := lemmaA5_4 h
      _ ≤ Λ * (Δ * T) * Δ ^ 2 := by gcongr
      _ = Λ * (Δ ^ 3 * T) := by ring
      _ = Λ * ψ ^ 3 := by rw [hΔ3T]
      _ ≤ _ := hψ3
  -- Pinsker's inequality: `TV ≤ 1/4 - δ`, so that `Pr_+(E_m) ≤ δ + (1/4 - δ) = 1/4`
  obtain ⟨hP0, hP1, hQ0, hQ1⟩ := zLaw_prob h
  have hTV : TVf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) ≤ 1 / 4 - δ := by
    calc _ ≤ Real.sqrt (KLf (zLaw T (Nplus α Δ T) m) (zLaw T (Nminus α Δ T) m) / 2) :=
          TVf_le_sqrt_KLf _ _ hP0 hP1 hQ0 hQ1
      _ ≤ Real.sqrt ((1 / 4 - δ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 4 - δ := Real.sqrt_sq (by linarith)
  have h5 := (lemmaA5_5 (cmax := cmax) h P ν).1
  have h2 := lemmaA5_2 h hc.le P ν hsafe
  set pp := prob ν (fun σ w => P.Em T m (obsSeq (hardInst T (Nplus α Δ T) cmax) σ) w) with hpp_def
  have hpp : pp ≤ 1 / 4 := by linarith
  -- outside `E_m`, `Reg ≥ c_max m ≥ c_max ΔT/2 = c_max ψ T^{2/3}/2`
  have hcmΔ : cmax * (Δ * T / 2) ≤ cmax * m := mul_le_mul_of_nonneg_left hmge hc.le
  have hcm : cmax * ψ * (T : ℝ) ^ ((2 : ℝ) / 3) / 2 ≤ cmax * m := by
    have e : cmax * ψ * (T : ℝ) ^ ((2 : ℝ) / 3) / 2 = cmax * (Δ * T / 2) := by
      rw [hΔT]; ring
    rw [e]
    exact hcmΔ
  have hcm0 : (0 : ℝ) ≤ cmax * m := by positivity
  have hpp3 : 3 / 4 * (cmax * m) ≤ cmax * m * (1 - pp) := by
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) / 4 ≤ 1 - pp by linarith) hcm0
    linarith
  constructor
  · refine le_trans ?_ (prob_reg_ge (c := cmax * ψ * (T : ℝ) ^ ((2 : ℝ) / 3) / 2) h hc.le hcm P ν)
    linarith
  · have hE := expect_ge h hc.le P ν
    calc 3 / 8 * cmax * ψ * (T : ℝ) ^ ((2 : ℝ) / 3) = 3 / 4 * (cmax * (Δ * T / 2)) := by
          rw [hΔT]; ring
      _ ≤ 3 / 4 * (cmax * m) := by linarith
      _ ≤ cmax * m * (1 - pp) := hpp3
      _ ≤ _ := hE

end Lower

end CertifiedEnsembles
