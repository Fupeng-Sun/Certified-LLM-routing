import Mathlib

/-!
# Lemma A.1: information in the individual models

An instance on `T` queries with `K` candidate models records the response `y_{kt}` of every
candidate model (`none` is an invalid response `⊥`), the response `y_{0t}` of the benchmark model,
the correct label `y⋆_t` and the costs. An ensemble `e = (𝓢, n)` returns the label `y` if
`v_{et}(y) = Σ_{k ∈ 𝓢} 𝟙{y_{kt} = y} ≥ n` and falls back to `y_{0t}` otherwise, as in (B.5).

The reference label `r_t` is either the correct label (`Ref.correct`) or the response of the
benchmark model (`Ref.bench`). The indicators `u_{kt} = 𝟙{y_{kt} ∈ 𝒴 ∖ {r_t}}` and
`u_{et} = (1 - f_{et}) 𝟙{y_{et} ≠ r_t}` record whether model `k` and ensemble `e` return a label
other than `r_t`; we work with the counts `W_k = Σ_t u_{kt} = T u(k)` and `W_e = T u(e)`.

* `marginal_a`: part (a), for every set of `|𝓢| - n + j` members (in particular the members with the
  smallest shares, which give the bound of the paper).
* `marginal_b`: part (b). The order statistic `u'_{[|𝓢'|-n'+1]}`, the `n'`-th largest of the shares,
  is characterized by `m ≤ W_{e'} ↔ n' ≤ #{k ∈ 𝓢' : m ≤ W_k}` for every `m ≥ 1`.
* `marginal_c`: part (c).
* `meets_only_if`: in the instance of part (b), an ensemble meets a bound on its share only if at
  least `|𝓢| - n + 1` of its members meet it on their own (the discussion after Lemma A.1).
* `agreement_unanimity_max` (Appendix A.5): the unanimity rule of all candidate models has the
  highest agreement among the nontrivial ensembles, for every instance.
-/

open Finset
open scoped Classical

namespace CertifiedEnsembles

namespace Marginal

/-- An instance: responses and costs of the `K` candidate models and of the benchmark model, and
the correct labels, on `T` queries. -/
structure Instance (K T : ℕ) (Y : Type*) where
  /-- The response `y_{kt}` of candidate model `k`; `none` is an invalid response. -/
  resp : Fin K → Fin T → Option Y
  /-- The response `y_{0t}` of the benchmark model. -/
  bench : Fin T → Option Y
  /-- The correct label `y⋆_t`. -/
  label : Fin T → Y
  /-- The cost `c_{kt}` of candidate model `k`. -/
  cost : Fin K → Fin T → ℝ
  /-- The cost `c_{0t}` of the benchmark model. -/
  cost₀ : Fin T → ℝ

/-- The two choices of the reference label `r_t`. -/
inductive Ref
  | correct
  | bench

variable {K T : ℕ} {Y : Type*}

/-- The reference label `r_t`: the correct label or the response of the benchmark model. -/
def ref (I : Instance K T Y) : Ref → Fin T → Option Y
  | .correct, t => some (I.label t)
  | .bench, t => I.bench t

/-- An ensemble `(𝓢, n)`: a nonempty set of candidate models and a threshold with
`⌊|𝓢|/2⌋ + 1 ≤ n ≤ |𝓢|`, that is, `|𝓢| < 2n` and `n ≤ |𝓢|`. -/
def IsEns (S : Finset (Fin K)) (n : ℕ) : Prop := S.Nonempty ∧ S.card < 2 * n ∧ n ≤ S.card

/-- The number `v_{et}(y)` of members that return the label `y`. -/
noncomputable def votes (I : Instance K T Y) (S : Finset (Fin K)) (t : Fin T) (y : Y) : ℕ :=
  (S.filter fun k => I.resp k t = some y).card

/-- The response `y_{et}` of the ensemble (B.5): a label with at least `n` votes, and the response
of the benchmark model if there is none. -/
noncomputable def out (I : Instance K T Y) (S : Finset (Fin K)) (n : ℕ) (t : Fin T) : Option Y :=
  if h : ∃ y, n ≤ votes I S t y then some (Classical.choose h) else I.bench t

/-- `u_{kt} = 1`: model `k` returns a valid label other than `r_t`. -/
def uK (I : Instance K T Y) (ρ : Ref) (k : Fin K) (t : Fin T) : Prop :=
  I.resp k t ≠ none ∧ I.resp k t ≠ ref I ρ t

/-- `u_{et} = 1`: the members of the ensemble return a label other than `r_t`. -/
def uE (I : Instance K T Y) (ρ : Ref) (S : Finset (Fin K)) (n : ℕ) (t : Fin T) : Prop :=
  ∃ y, n ≤ votes I S t y ∧ some y ≠ ref I ρ t

/-- `W_k = T u(k)`. -/
noncomputable def W (I : Instance K T Y) (ρ : Ref) (k : Fin K) : ℕ :=
  (univ.filter fun t => uK I ρ k t).card

/-- `W_e = T u(e)`. -/
noncomputable def WE (I : Instance K T Y) (ρ : Ref) (S : Finset (Fin K)) (n : ℕ) : ℕ :=
  (univ.filter fun t => uE I ρ S n t).card

/-- The number of invalid responses of candidate model `k`. -/
noncomputable def inv (I : Instance K T Y) (k : Fin K) : ℕ :=
  (univ.filter fun t => I.resp k t = none).card

/-- The number of queries on which candidate model `k` returns the valid label `r_t`: `T p_k` for
the correct label and `T q_k` for the response of the benchmark model (Appendix A.5). -/
noncomputable def hitK (I : Instance K T Y) (ρ : Ref) (k : Fin K) : ℕ :=
  (univ.filter fun t => I.resp k t ≠ none ∧ I.resp k t = ref I ρ t).card

/-- The number `T p₀` of queries on which the benchmark model is correct. -/
noncomputable def benchAcc (I : Instance K T Y) : ℕ :=
  (univ.filter fun t => I.bench t = some (I.label t)).card

/-- The number of invalid responses of the benchmark model. -/
noncomputable def benchInv (I : Instance K T Y) : ℕ :=
  (univ.filter fun t => I.bench t = none).card

/-- The number of queries on which the ensemble returns `r_t`: `T x(e)` for the correct label and
`T a(e)` for the response of the benchmark model. -/
noncomputable def hit (I : Instance K T Y) (ρ : Ref) (S : Finset (Fin K)) (n : ℕ) : ℕ :=
  (univ.filter fun t => out I S n t = ref I ρ t).card

/-- The smallest of the counts `W_k`, `k ∈ [K]` (zero if there is no candidate model). -/
noncomputable def Wmin (I : Instance K T Y) (ρ : Ref) : ℕ :=
  if h : (univ : Finset (Fin K)).Nonempty then univ.inf' h (W I ρ) else 0

/-! ## Elementary facts -/

namespace MarginalAux

theorem card_lt_eq {m : ℕ} (h : m ≤ T) : (univ.filter fun t : Fin T => t.val < m).card = m := by
  have : (univ.filter fun t : Fin T => t.val < m).map Fin.valEmbedding = Finset.range m := by
    ext s
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hs; exact ⟨⟨s, by omega⟩, hs, rfl⟩
  rw [← card_map, this, card_range]

theorem card_Ico_eq {a b : ℕ} (hab : a ≤ b) (h : b ≤ T) :
    (univ.filter fun t : Fin T => a ≤ t.val ∧ t.val < b).card = b - a := by
  have hsplit := card_filter_add_card_filter_not (s := univ.filter fun t : Fin T => t.val < b)
    (fun t : Fin T => t.val < a)
  rw [filter_filter, filter_filter, card_lt_eq h] at hsplit
  have e1 : (univ.filter fun t : Fin T => t.val < b ∧ t.val < a) =
      univ.filter fun t : Fin T => t.val < a := by
    ext t; simp only [mem_filter, mem_univ, true_and]; omega
  have e2 : (univ.filter fun t : Fin T => t.val < b ∧ ¬ t.val < a) =
      univ.filter fun t : Fin T => a ≤ t.val ∧ t.val < b := by
    ext t; simp only [mem_filter, mem_univ, true_and]; omega
  rw [e1, e2, card_lt_eq (hab.trans h)] at hsplit
  omega

/-- Rotation of the positions by `o`: position `t` is sent to `t - o` modulo `T`. -/
def rotV (o : ℕ) (t : Fin T) : ℕ := if o ≤ t.val then t.val - o else t.val + T - o

theorem rotV_lt {o : ℕ} (ho : o ≤ T) (t : Fin T) : rotV o t < T := by
  have := t.isLt
  unfold rotV; split_ifs <;> omega

/-- The inverse of the rotation. -/
def rotInvV (o : ℕ) (s : Fin T) : ℕ := if s.val + o < T then s.val + o else s.val + o - T

theorem rotInvV_lt {o : ℕ} (ho : o ≤ T) (s : Fin T) : rotInvV o s < T := by
  have := s.isLt
  unfold rotInvV; split_ifs <;> omega

/-- The rotation is a bijection, so that it preserves the number of positions with a property. -/
theorem card_rot {o : ℕ} (ho : o ≤ T) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun t : Fin T => P (rotV o t)).card = (univ.filter fun t : Fin T => P t.val).card := by
  have h1 : ∀ s : Fin T, rotV o (⟨rotInvV o s, rotInvV_lt ho s⟩ : Fin T) = s.val := by
    intro s
    have := s.isLt
    unfold rotV rotInvV
    simp only
    split_ifs <;> omega
  have h2 : ∀ t : Fin T, rotInvV o (⟨rotV o t, rotV_lt ho t⟩ : Fin T) = t.val := by
    intro t
    have := t.isLt
    unfold rotV rotInvV
    simp only
    split_ifs <;> omega
  refine card_nbij' (fun t => (⟨rotV o t, rotV_lt ho t⟩ : Fin T))
    (fun s => (⟨rotInvV o s, rotInvV_lt ho s⟩ : Fin T)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    exact ht
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢
    rw [h1 s]; exact hs
  · intro t _
    exact Fin.ext (h2 t)
  · intro s _
    exact Fin.ext (h1 s)

/-- The block `[o, o + w)` of positions is the set of positions that the rotation by `o` sends
below `w`. -/
theorem rotV_lt_iff {o w : ℕ} (h : o + w ≤ T) (t : Fin T) :
    rotV o t < w ↔ o ≤ t.val ∧ t.val < o + w := by
  have := t.isLt
  unfold rotV; split_ifs <;> omega

theorem votes_le_card (I : Instance K T Y) (S : Finset (Fin K)) (t : Fin T) (y : Y) :
    votes I S t y ≤ S.card := card_filter_le _ _

/-- Since `|𝓢| < 2n`, at most one label has `n` votes. -/
theorem votes_unique (I : Instance K T Y) {S : Finset (Fin K)} {n : ℕ} (hn : S.card < 2 * n)
    {t : Fin T} {y y' : Y} (hy : n ≤ votes I S t y) (hy' : n ≤ votes I S t y') : y = y' := by
  by_contra hne
  have hdisj : Disjoint (S.filter fun k => I.resp k t = some y)
      (S.filter fun k => I.resp k t = some y') := by
    rw [disjoint_left]
    intro k h1 h2
    rw [mem_filter] at h1 h2
    exact hne (Option.some_injective _ (h1.2.symm.trans h2.2))
  have h1 := card_union_of_disjoint hdisj
  have h2 : ((S.filter fun k => I.resp k t = some y) ∪
      (S.filter fun k => I.resp k t = some y')).card ≤ S.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  unfold votes at hy hy'
  omega

theorem out_eq_some (I : Instance K T Y) {S : Finset (Fin K)} {n : ℕ} (hn : S.card < 2 * n)
    {t : Fin T} {y : Y} (hy : n ≤ votes I S t y) : out I S n t = some y := by
  have h : ∃ y, n ≤ votes I S t y := ⟨y, hy⟩
  unfold out
  rw [dif_pos h]
  exact congrArg some (votes_unique I hn (Classical.choose_spec h) hy)

theorem out_eq_bench (I : Instance K T Y) {S : Finset (Fin K)} {n : ℕ} {t : Fin T}
    (h : ¬ ∃ y, n ≤ votes I S t y) : out I S n t = I.bench t := by
  unfold out
  rw [dif_neg h]

end MarginalAux

open MarginalAux

/-- `u_{et} = (1 - f_{et}) 𝟙{y_{et} ≠ r_t}`: the definition of `u_{et}` through the response and
the fallback indicator of (B.5) agrees with `uE`. -/
theorem uE_iff (I : Instance K T Y) (ρ : Ref) {S : Finset (Fin K)} {n : ℕ} (hn : S.card < 2 * n)
    (t : Fin T) :
    uE I ρ S n t ↔ (∃ y, n ≤ votes I S t y) ∧ out I S n t ≠ ref I ρ t := by
  constructor
  · rintro ⟨y, hy, hne⟩
    exact ⟨⟨y, hy⟩, by rw [out_eq_some I hn hy]; exact hne⟩
  · rintro ⟨⟨y, hy⟩, hne⟩
    exact ⟨y, hy, by rw [← out_eq_some I hn hy]; exact hne⟩

/-- On every query, the counts of invalid responses, of valid labels other than `r_t` and of the
label `r_t` add up to `T`. -/
theorem partition (I : Instance K T Y) (ρ : Ref) (k : Fin K) :
    inv I k + W I ρ k + hitK I ρ k = T := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
    (fun t => I.resp k t = none)
  have h2 := card_filter_add_card_filter_not
    (s := univ.filter fun t : Fin T => ¬ I.resp k t = none) (fun t => I.resp k t = ref I ρ t)
  rw [filter_filter, filter_filter] at h2
  rw [card_univ, Fintype.card_fin] at h1
  have e1 : (univ.filter fun t : Fin T => ¬ I.resp k t = none ∧ I.resp k t = ref I ρ t) =
      univ.filter fun t => I.resp k t ≠ none ∧ I.resp k t = ref I ρ t :=
    filter_congr (fun _ _ => Iff.rfl)
  have e2 : (univ.filter fun t : Fin T => ¬ I.resp k t = none ∧ ¬ I.resp k t = ref I ρ t) =
      univ.filter fun t => uK I ρ k t := filter_congr (fun _ _ => Iff.rfl)
  rw [e1, e2] at h2
  unfold inv W hitK
  omega

/-- The benchmark model is correct and invalid on disjoint sets of queries. -/
theorem benchAcc_add_benchInv (I : Instance K T Y) : benchAcc I + benchInv I ≤ T := by
  have hdisj : Disjoint (univ.filter fun t : Fin T => I.bench t = some (I.label t))
      (univ.filter fun t => I.bench t = none) := by
    rw [disjoint_left]
    intro t h1 h2
    rw [mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Option.some_ne_none _ h2.2
  have := card_union_of_disjoint hdisj
  have h := card_le_univ ((univ.filter fun t : Fin T => I.bench t = some (I.label t)) ∪
    (univ.filter fun t => I.bench t = none))
  rw [Fintype.card_fin] at h
  unfold benchAcc benchInv
  omega

/-- An ensemble returns `r_t` only if its members do not return another label:
`x_{et} ≤ 1 - u_{et}` and `a_{et} ≤ 1 - u_{et}`, so that `hit + W_e ≤ T`. -/
theorem hit_add_WE_le (I : Instance K T Y) (ρ : Ref) {S : Finset (Fin K)} {n : ℕ}
    (hn : S.card < 2 * n) : hit I ρ S n + WE I ρ S n ≤ T := by
  have hdisj : Disjoint (univ.filter fun t : Fin T => out I S n t = ref I ρ t)
      (univ.filter fun t => uE I ρ S n t) := by
    rw [disjoint_left]
    intro t h1 h2
    rw [mem_filter] at h1 h2
    exact ((uE_iff I ρ hn t).mp h2.2).2 h1.2
  have := card_union_of_disjoint hdisj
  have h := card_le_univ ((univ.filter fun t : Fin T => out I S n t = ref I ρ t) ∪
    (univ.filter fun t => uE I ρ S n t))
  rw [Fintype.card_fin] at h
  unfold hit WE
  omega

/-- For the response of the benchmark model as the reference, `a_{et} = 1 - u_{et}`. -/
theorem hit_add_WE_bench (I : Instance K T Y) {S : Finset (Fin K)} {n : ℕ}
    (hn : S.card < 2 * n) : hit I .bench S n + WE I .bench S n = T := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
    (fun t => out I S n t = ref I .bench t)
  rw [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun t : Fin T => ¬ out I S n t = ref I .bench t) =
      univ.filter fun t => uE I .bench S n t := by
    ext t
    simp only [mem_filter, mem_univ, true_and]
    rw [uE_iff I .bench hn t]
    constructor
    · intro hne
      refine ⟨?_, hne⟩
      by_contra hno
      exact hne (by rw [out_eq_bench I hno]; rfl)
    · exact fun h => h.2
  rw [e] at h
  unfold hit WE
  exact h

/-! ## Part (a) -/

/-- **Lemma A.1(a)**, in counts. For `j ≤ n` and every set `𝓐 ⊆ 𝓢` of `|𝓢| - n + j` members,
`j W_e ≤ Σ_{k ∈ 𝓐} W_k`. The bound of the paper takes for `𝓐` the members with the smallest
shares `u(k)`. -/
theorem marginal_a (I : Instance K T Y) (ρ : Ref) {S A : Finset (Fin K)} {n j : ℕ}
    (hA : A ⊆ S) (hcard : A.card + n = S.card + j) :
    j * WE I ρ S n ≤ ∑ k ∈ A, W I ρ k := by
  have hpt : ∀ t : Fin T, j * (if uE I ρ S n t then 1 else 0) ≤
      (A.filter fun k => uK I ρ k t).card := by
    intro t
    split_ifs with hu
    · obtain ⟨y, hy, hne⟩ := hu
      set V := S.filter fun k => I.resp k t = some y
      have hsub : V ⊆ (V ∩ A) ∪ (S \ A) := by
        intro k hk
        have hkS : k ∈ S := (mem_filter.mp hk).1
        by_cases hkA : k ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨hk, hkA⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hkS, hkA⟩)
      have h1 := card_le_card hsub
      have h2 := card_union_le (V ∩ A) (S \ A)
      have h3 : (S \ A).card = S.card - A.card := card_sdiff_of_subset hA
      have h4 : (V ∩ A) ⊆ A.filter fun k => uK I ρ k t := by
        intro k hk
        rw [mem_inter] at hk
        have hv := (mem_filter.mp hk.1).2
        refine mem_filter.mpr ⟨hk.2, ?_, ?_⟩
        · rw [hv]; exact Option.some_ne_none y
        · rw [hv]; exact hne
      have h5 := card_le_card h4
      have h6 : A.card ≤ S.card := card_le_card hA
      have hV : n ≤ V.card := hy
      omega
    · simp
  calc j * WE I ρ S n = ∑ t, j * (if uE I ρ S n t then 1 else 0) := by
        unfold WE; rw [card_filter, mul_sum]
    _ ≤ ∑ t, (A.filter fun k => uK I ρ k t).card := sum_le_sum (fun t _ => hpt t)
    _ = ∑ k ∈ A, W I ρ k := by
        unfold W
        simp_rw [card_filter]
        exact sum_comm

/-- **Lemma A.1(a)** in shares: `u(e) ≤ 1` and `u(e) ≤ (1/j) Σ_{k ∈ 𝓐} u(k)` for `1 ≤ j ≤ n` and
every set `𝓐 ⊆ 𝓢` of `|𝓢| - n + j` members. -/
theorem marginal_a_share (I : Instance K T Y) (ρ : Ref) {S A : Finset (Fin K)} {n j : ℕ}
    (hT : 0 < T) (hj : 1 ≤ j) (hA : A ⊆ S) (hcard : A.card + n = S.card + j) :
    (WE I ρ S n : ℝ) / T ≤ 1 ∧
      (WE I ρ S n : ℝ) / T ≤ 1 / j * ∑ k ∈ A, (W I ρ k : ℝ) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  constructor
  · rw [div_le_one hT']
    have := card_le_univ (univ.filter fun t : Fin T => uE I ρ S n t)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  · have h := marginal_a I ρ hA hcard
    have h' : (j : ℝ) * WE I ρ S n ≤ ∑ k ∈ A, (W I ρ k : ℝ) := by exact_mod_cast h
    rw [← sum_div]
    calc (WE I ρ S n : ℝ) / T = 1 / j * ((j * WE I ρ S n) / T) := by field_simp
      _ ≤ 1 / j * ((∑ k ∈ A, (W I ρ k : ℝ)) / T) := by gcongr

/-! ## Parts (b) and (c): the instances with nested errors -/

/-- The responses of the constructed instances: the label `B` on the first `w` positions, an
invalid response on the next `i`, and the label `A` on the rest. -/
def pat (A B : Y) (w i s : ℕ) : Option Y :=
  if s < w then some B else if s < w + i then none else some A

/-- The instance of the proofs of parts (b) and (c). Candidate model `k` returns the pattern
`pat A B W_k I_k` on the positions rotated by `off k` (no rotation in part (b)); the reference
label is `A` on every query; the costs are those of the given instance. -/
noncomputable def nested (I : Instance K T Y) (ρ : Ref) (A B : Y) (off : Fin K → ℕ) :
    Instance K T Y where
  resp k t := pat A B (W I ρ k) (inv I k) (rotV (off k) t)
  bench t := match ρ with
    | .correct => if t.val < benchAcc I then some A
        else if t.val < benchAcc I + benchInv I then none else some B
    | .bench => some A
  label t := match ρ with
    | .correct => A
    | .bench => if t.val < benchAcc I then A else B
  cost := I.cost
  cost₀ := I.cost₀

section Nested

variable (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B) (off : Fin K → ℕ)

include hAB

omit hAB in
theorem nested_ref (t : Fin T) : ref (nested I ρ A B off) ρ t = some A := by
  cases ρ <;> rfl

theorem nested_uK (k : Fin K) (t : Fin T) :
    uK (nested I ρ A B off) ρ k t ↔ rotV (off k) t < W I ρ k := by
  unfold uK
  rw [nested_ref I ρ off t]
  show pat A B _ _ _ ≠ none ∧ pat A B _ _ _ ≠ some A ↔ _
  unfold pat
  split_ifs with h1 h2 <;> simp [h1, Ne.symm hAB]

theorem nested_resp_B (k : Fin K) (t : Fin T) :
    (nested I ρ A B off).resp k t = some B ↔ rotV (off k) t < W I ρ k := by
  show pat A B _ _ _ = some B ↔ _
  unfold pat
  split_ifs with h1 h2 <;> simp [h1, hAB]

omit hAB in
theorem nested_resp_mem (k : Fin K) (t : Fin T) :
    (nested I ρ A B off).resp k t = some A ∨ (nested I ρ A B off).resp k t = some B ∨
      (nested I ρ A B off).resp k t = none := by
  show pat A B _ _ _ = _ ∨ pat A B _ _ _ = _ ∨ pat A B _ _ _ = _
  unfold pat
  split_ifs <;> simp

variable {off}

theorem nested_W (hoff : ∀ k, off k ≤ T) (k : Fin K) :
    W (nested I ρ A B off) ρ k = W I ρ k := by
  have hp := partition I ρ k
  show (univ.filter fun t => uK (nested I ρ A B off) ρ k t).card = W I ρ k
  simp_rw [nested_uK I ρ hAB off k]
  convert (card_rot (hoff k) (fun s => s < W I ρ k)).trans
    (card_lt_eq (T := T) (m := W I ρ k) (by omega))

theorem nested_inv (hoff : ∀ k, off k ≤ T) (k : Fin K) :
    inv (nested I ρ A B off) k = inv I k := by
  have hp := partition I ρ k
  show (univ.filter fun t => (nested I ρ A B off).resp k t = none).card = inv I k
  have e : ∀ t, (nested I ρ A B off).resp k t = none ↔
      W I ρ k ≤ rotV (off k) t ∧ rotV (off k) t < W I ρ k + inv I k := by
    intro t
    show pat A B _ _ _ = none ↔ _
    unfold pat
    split_ifs with h1 h2 <;> simp <;> omega
  simp_rw [e]
  convert (card_rot (hoff k) (fun s => W I ρ k ≤ s ∧ s < W I ρ k + inv I k)).trans
    (card_Ico_eq (T := T) (a := W I ρ k) (b := W I ρ k + inv I k) (by omega) (by omega)) using 1
  omega

theorem nested_hitK (hoff : ∀ k, off k ≤ T) (k : Fin K) :
    hitK (nested I ρ A B off) ρ k = hitK I ρ k := by
  have h1 := partition I ρ k
  have h2 := partition (nested I ρ A B off) ρ k
  rw [nested_W I ρ hAB hoff k, nested_inv I ρ hAB hoff k] at h2
  omega

theorem nested_benchAcc : benchAcc (nested I ρ A B off) = benchAcc I := by
  have hb := benchAcc_add_benchInv I
  unfold benchAcc
  cases ρ with
  | correct =>
    have e : ∀ t : Fin T, (nested I .correct A B off).bench t =
        some ((nested I .correct A B off).label t) ↔ t.val < benchAcc I := by
      intro t
      show (if t.val < benchAcc I then some A
        else if t.val < benchAcc I + benchInv I then none else some B) = some A ↔ _
      split_ifs with h1 h2 <;> simp [h1, hAB.symm]
    simp_rw [e]
    exact card_lt_eq (by omega)
  | bench =>
    have e : ∀ t : Fin T, (nested I .bench A B off).bench t =
        some ((nested I .bench A B off).label t) ↔ t.val < benchAcc I := by
      intro t
      show some A = some (if t.val < benchAcc I then A else B) ↔ _
      split_ifs with h1 <;> simp [h1, hAB]
    simp_rw [e]
    exact card_lt_eq (by omega)

omit hAB in
theorem nested_benchInv_correct : benchInv (nested I .correct A B off) = benchInv I := by
  have hb := benchAcc_add_benchInv I
  unfold benchInv
  have e : ∀ t : Fin T, (nested I .correct A B off).bench t = none ↔
      benchAcc I ≤ t.val ∧ t.val < benchAcc I + benchInv I := by
    intro t
    show (if t.val < benchAcc I then some A
      else if t.val < benchAcc I + benchInv I then none else some B) = none ↔ _
    split_ifs with h1 h2 <;> simp <;> omega
  simp_rw [e]
  rw [card_Ico_eq (by omega) (by omega)]
  unfold benchInv
  omega

/-- In the constructed instances, the members of an ensemble return a label other than `A` if and
only if at least `n` of them return `B`. -/
theorem nested_uE {S : Finset (Fin K)} {n : ℕ} (hn : 1 ≤ n) (t : Fin T) :
    uE (nested I ρ A B off) ρ S n t ↔
      n ≤ (S.filter fun k => rotV (off k) t < W I ρ k).card := by
  unfold uE
  rw [nested_ref I ρ off t]
  have hB : votes (nested I ρ A B off) S t B =
      (S.filter fun k => rotV (off k) t < W I ρ k).card := by
    unfold votes
    congr 1
    ext k
    simp only [mem_filter]
    rw [nested_resp_B I ρ hAB off k t]
  constructor
  · rintro ⟨y, hy, hne⟩
    by_cases hyB : y = B
    · subst hyB; rw [← hB]; exact hy
    · exfalso
      have h0 : votes (nested I ρ A B off) S t y = 0 := by
        unfold votes
        rw [card_eq_zero, filter_eq_empty_iff]
        intro k _ hk
        rcases nested_resp_mem I ρ off k t with h | h | h <;> rw [h] at hk
        · exact hne (congrArg some (Option.some_injective _ hk).symm)
        · exact hyB (Option.some_injective _ hk).symm
        · exact Option.some_ne_none _ hk.symm
      omega
  · intro h
    exact ⟨B, by rw [hB]; exact h, fun h' => hAB (Option.some_injective _ h').symm⟩

end Nested

/-- **Lemma A.1(b).** For two labels `A ≠ B`, there is an instance in which the reference label is
`A` on every query, candidate model `k` returns a label other than `A` exactly on the queries
`t < W_k` and this label is always `B` (nested errors), every candidate model has the same count
`W_k`, the same number of invalid responses and the same costs, the benchmark model has the same
accuracy and the same costs (and, for the correct label as reference, the same number of invalid
responses), and every ensemble `e' = (𝓢', n')` with `n' ≥ 1` attains the `n'`-th largest of the
counts `W_k`, `k ∈ 𝓢'`, that is, the `(|𝓢'| - n' + 1)`-th smallest. The last statement
characterizes this order statistic: `m ≤ W_{e'}` if and only if at least `n'` members have
`m ≤ W_k`. -/
theorem marginal_b (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B) :
    let I' := nested I ρ A B (fun _ => 0)
    (∀ t, ref I' ρ t = some A) ∧
    (∀ k t, uK I' ρ k t ↔ t.val < W I ρ k) ∧
    (∀ k t, uK I' ρ k t → I'.resp k t = some B) ∧
    (∀ k, W I' ρ k = W I ρ k) ∧ (∀ k, inv I' k = inv I k) ∧ (∀ k, hitK I' ρ k = hitK I ρ k) ∧
    benchAcc I' = benchAcc I ∧ (ρ = .correct → benchInv I' = benchInv I) ∧
    I'.cost = I.cost ∧ I'.cost₀ = I.cost₀ ∧
    (∀ (S' : Finset (Fin K)) (n' m : ℕ), 1 ≤ n' → 1 ≤ m →
      (m ≤ WE I' ρ S' n' ↔ n' ≤ (S'.filter fun k => m ≤ W I ρ k).card)) := by
  intro I'
  have hoff : ∀ k : Fin K, (fun _ => 0) k ≤ T := fun _ => Nat.zero_le _
  have hrot : ∀ t : Fin T, rotV 0 t = t.val := fun t => by simp [rotV]
  refine ⟨nested_ref I ρ _, fun k t => ?_, fun k t h => ?_, nested_W I ρ hAB hoff,
    nested_inv I ρ hAB hoff, nested_hitK I ρ hAB hoff, nested_benchAcc I ρ hAB,
    fun h => by subst h; exact nested_benchInv_correct I, rfl, rfl, ?_⟩
  · rw [nested_uK I ρ hAB _ k t, hrot]
  · rw [nested_uK I ρ hAB _ k t] at h
    exact (nested_resp_B I ρ hAB _ k t).mpr h
  · intro S' n' m hn' hm
    have hWT : ∀ k, W I ρ k ≤ T := fun k => by have := partition I ρ k; omega
    have hc : ∀ t : Fin T, uE I' ρ S' n' t ↔
        n' ≤ (S'.filter fun k => t.val < W I ρ k).card := by
      intro t
      rw [nested_uE I ρ hAB hn' t]
      simp only [hrot]
    have hmono : ∀ a b : ℕ, a ≤ b → (S'.filter fun k => b < W I ρ k).card ≤
        (S'.filter fun k => a < W I ρ k).card := fun a b hab =>
      card_le_card (fun k hk => by
        rw [mem_filter] at hk ⊢; exact ⟨hk.1, by omega⟩)
    have hshift : (S'.filter fun k => m ≤ W I ρ k) = S'.filter fun k => m - 1 < W I ρ k := by
      ext k; simp only [mem_filter]; exact and_congr_right (fun _ => by omega)
    rw [hshift]
    constructor
    · intro hle
      by_contra hlt
      rw [not_le] at hlt
      have hsub : (univ.filter fun t => uE I' ρ S' n' t) ⊆
          univ.filter fun t : Fin T => t.val < m - 1 := by
        intro t ht
        rw [mem_filter, hc] at ht
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        by_contra hge
        rw [not_lt] at hge
        have := hmono (m - 1) t.val hge
        omega
      have h1 := card_le_card hsub
      have h2 : (univ.filter fun t : Fin T => t.val < m - 1).card ≤ m - 1 := by
        have : (univ.filter fun t : Fin T => t.val < m - 1) ⊆
            univ.filter fun t : Fin T => t.val < min (m - 1) T := by
          intro t ht; rw [mem_filter] at ht ⊢; exact ⟨mem_univ _, by have := t.isLt; omega⟩
        exact (card_le_card this).trans (by rw [card_lt_eq (min_le_right _ _)]; omega)
      unfold WE at hle
      omega
    · intro hge
      obtain ⟨k, hk⟩ : (S'.filter fun k => m - 1 < W I ρ k).Nonempty := by
        rw [← card_pos]; omega
      have hmT : m ≤ T := by have := hWT k; have := (mem_filter.mp hk).2; omega
      have hsub : (univ.filter fun t : Fin T => t.val < m) ⊆
          univ.filter fun t => uE I' ρ S' n' t := by
        intro t ht
        rw [mem_filter] at ht
        rw [mem_filter, hc]
        exact ⟨mem_univ _, hge.trans (hmono t.val (m - 1) (by omega))⟩
      have := card_le_card hsub
      rw [card_lt_eq hmT] at this
      exact this

/-- The characterization of the order statistic in part (b), on its own. -/
theorem nested_char (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B)
    (S' : Finset (Fin K)) {n' m : ℕ} (hn' : 1 ≤ n') (hm : 1 ≤ m) :
    m ≤ WE (nested I ρ A B (fun _ => 0)) ρ S' n' ↔ n' ≤ (S'.filter fun k => m ≤ W I ρ k).card :=
  (marginal_b I ρ hAB).2.2.2.2.2.2.2.2.2.2 S' n' m hn' hm

/-- In the instance of part (b), an ensemble whose members all have the count `W_k = w` has the
count `W_e = w`. -/
theorem nested_WE_const (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B)
    {S : Finset (Fin K)} {n w : ℕ} (hn : 1 ≤ n) (hnS : n ≤ S.card)
    (hw : ∀ k ∈ S, W I ρ k = w) : WE (nested I ρ A B (fun _ => 0)) ρ S n = w := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have := (nested_char I ρ hAB S hn (m := w + 1) (by omega)).mp h
    have e : (S.filter fun k => w + 1 ≤ W I ρ k) = ∅ := by
      rw [filter_eq_empty_iff]
      intro k hk; rw [hw k hk]; omega
    rw [e, card_empty] at this
    omega
  · rcases Nat.eq_zero_or_pos w with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · rw [nested_char I ρ hAB S hn hpos]
      rw [filter_true_of_mem (fun k hk => (hw k hk).ge)]
      exact hnS

/-- A one-member ensemble `({k}, 1)` returns a label other than `r_t` exactly when model `k` does:
`W_{({k},1)} = W_k`. -/
theorem WE_singleton (I : Instance K T Y) (ρ : Ref) (k : Fin K) : WE I ρ {k} 1 = W I ρ k := by
  unfold WE W
  congr 1
  apply filter_congr
  intro t _
  unfold uE uK votes
  constructor
  · rintro ⟨y, hy, hne⟩
    rw [filter_singleton] at hy
    split_ifs at hy with h
    · rw [h]; exact ⟨Option.some_ne_none y, hne⟩
    · simp at hy
  · rintro ⟨hv, hne⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hv
    refine ⟨y, ?_, by rw [← hy]; exact hne⟩
    rw [filter_singleton, if_pos hy, card_singleton]

/-- The offsets of part (c): the members of `𝓢` take consecutive blocks of positions in the
order of their indices. -/
noncomputable def offsets (I : Instance K T Y) (ρ : Ref) (S : Finset (Fin K)) (k : Fin K) : ℕ :=
  if k ∈ S then ∑ j ∈ S.filter (· < k), W I ρ j else 0

theorem offsets_add_le (I : Instance K T Y) (ρ : Ref) {S : Finset (Fin K)} {k k' : Fin K}
    (hk : k ∈ S) (hk' : k' ∈ S) (hlt : k < k') :
    offsets I ρ S k + W I ρ k ≤ offsets I ρ S k' := by
  unfold offsets
  rw [if_pos hk, if_pos hk']
  have hnot : k ∉ S.filter (· < k) := by simp
  rw [add_comm, ← sum_insert hnot]
  apply sum_le_sum_of_subset
  intro j hj
  rw [mem_insert] at hj
  rw [mem_filter]
  rcases hj with rfl | hj
  · exact ⟨hk, hlt⟩
  · rw [mem_filter] at hj; exact ⟨hj.1, lt_trans hj.2 hlt⟩

theorem offsets_add_le_total (I : Instance K T Y) (ρ : Ref) {S : Finset (Fin K)} {k : Fin K}
    (hk : k ∈ S) : offsets I ρ S k + W I ρ k ≤ ∑ j ∈ S, W I ρ j := by
  unfold offsets
  rw [if_pos hk]
  have hnot : k ∉ S.filter (· < k) := by simp
  rw [add_comm, ← sum_insert hnot]
  apply sum_le_sum_of_subset
  intro j hj
  rw [mem_insert] at hj
  rcases hj with rfl | hj
  · exact hk
  · exact (mem_filter.mp hj).1

/-- **Lemma A.1(c).** If `n ≥ 2` and `Σ_{k ∈ 𝓢} u(k) ≤ 1`, there is an instance with the same
counts `W_k`, the same numbers of invalid responses, the same accuracy of the benchmark model and the
same costs as in part (b), in which the ensemble `(𝓢, n)` never returns a label other than `r_t`:
`u(e) = 0`. -/
theorem marginal_c (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B) {S : Finset (Fin K)}
    {n : ℕ} (hn : 2 ≤ n) (hsum : ∑ k ∈ S, W I ρ k ≤ T) :
    let I' := nested I ρ A B (offsets I ρ S)
    (∀ k, W I' ρ k = W I ρ k) ∧ (∀ k, inv I' k = inv I k) ∧ (∀ k, hitK I' ρ k = hitK I ρ k) ∧
    benchAcc I' = benchAcc I ∧ (ρ = .correct → benchInv I' = benchInv I) ∧
    I'.cost = I.cost ∧ I'.cost₀ = I.cost₀ ∧ WE I' ρ S n = 0 := by
  intro I'
  have hoff : ∀ k, offsets I ρ S k ≤ T := by
    intro k
    by_cases hk : k ∈ S
    · have := offsets_add_le_total I ρ hk; omega
    · unfold offsets; rw [if_neg hk]; exact Nat.zero_le _
  refine ⟨nested_W I ρ hAB hoff, nested_inv I ρ hAB hoff, nested_hitK I ρ hAB hoff,
    nested_benchAcc I ρ hAB, fun h => by subst h; exact nested_benchInv_correct I, rfl, rfl, ?_⟩
  unfold WE
  rw [card_eq_zero, filter_eq_empty_iff]
  intro t _ ht
  rw [nested_uE I ρ hAB (by omega) t] at ht
  -- at most one member of `𝓢` has position `t` in its block
  have hle : (S.filter fun k => rotV (offsets I ρ S k) t < W I ρ k).card ≤ 1 := by
    rw [card_le_one]
    intro k hk k' hk'
    rw [mem_filter] at hk hk'
    rw [rotV_lt_iff (offsets_add_le_total I ρ hk.1 |>.trans hsum)] at hk
    rw [rotV_lt_iff (offsets_add_le_total I ρ hk'.1 |>.trans hsum)] at hk'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := offsets_add_le I ρ hk.1 hk'.1 hlt; omega
    · have := offsets_add_le I ρ hk'.1 hk.1 hlt; omega
  omega

/-- In the instance of part (b), an ensemble `(𝓢, n)` meets a bound `W_e ≤ M` only if at least
`|𝓢| - n + 1` of its members meet the same bound on their own, `W_k ≤ M`. -/
theorem meets_only_if (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B)
    {S : Finset (Fin K)} {n : ℕ} (hn : 1 ≤ n) (hnS : n ≤ S.card) {M : ℕ}
    (hM : WE (nested I ρ A B (fun _ => 0)) ρ S n ≤ M) :
    S.card - n + 1 ≤ (S.filter fun k => W I ρ k ≤ M).card := by
  have hb := (marginal_b I ρ hAB).2.2.2.2.2.2.2.2.2.2 S n (M + 1) hn (by omega)
  have hlt : ¬ n ≤ (S.filter fun k => M + 1 ≤ W I ρ k).card := by
    rw [← hb]; omega
  have hsplit := card_filter_add_card_filter_not (s := S) (fun k => W I ρ k ≤ M)
  have e : (S.filter fun k => ¬ W I ρ k ≤ M) = S.filter fun k => M + 1 ≤ W I ρ k := by
    ext k; simp only [mem_filter]; exact and_congr_right (fun _ => by omega)
  rw [e] at hsplit
  omega

/-- In the instance of part (b), every nontrivial ensemble returns a label other than `r_t` on
at least as many queries as the candidate model with the fewest such labels:
`W_{e'} ≥ min_k W_k`. -/
theorem nested_WE_ge_Wmin (I : Instance K T Y) (ρ : Ref) {A B : Y} (hAB : A ≠ B)
    {S : Finset (Fin K)} {n : ℕ} (hn : 1 ≤ n) (hnS : n ≤ S.card) :
    Wmin I ρ ≤ WE (nested I ρ A B (fun _ => 0)) ρ S n := by
  rcases Nat.eq_zero_or_pos (Wmin I ρ) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hb := (marginal_b I ρ hAB).2.2.2.2.2.2.2.2.2.2 S n (Wmin I ρ) hn hpos
    rw [hb]
    have hall : (S.filter fun k => Wmin I ρ ≤ W I ρ k) = S := by
      apply filter_true_of_mem
      intro k _
      unfold Wmin
      have hne : (univ : Finset (Fin K)).Nonempty := ⟨k, mem_univ _⟩
      rw [dif_pos hne]
      exact inf'_le _ (mem_univ k)
    rw [hall]; exact hnS

/-! ## Appendix A.5: the unanimity rule of all candidate models -/

/-- **Appendix A.5.** Under any joint distribution of the answers, that is, in every instance, the
unanimity rule of all candidate models agrees with the benchmark model at least as often as any
nontrivial ensemble: it returns a label other than `y_{0t}` only if all candidate models return the
same such label, and every nontrivial ensemble then returns this label as well. -/
theorem agreement_unanimity_max (I : Instance K T Y) (hK : 0 < K) {S : Finset (Fin K)} {n : ℕ}
    (he : IsEns S n) : hit I .bench S n ≤ hit I .bench univ K := by
  obtain ⟨_, hn, hnS⟩ := he
  have hK2 : (univ : Finset (Fin K)).card < 2 * K := by rw [card_univ, Fintype.card_fin]; omega
  apply card_le_card
  intro t ht
  rw [mem_filter] at ht ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hne
  by_cases hall : ∃ y, K ≤ votes I univ t y
  · obtain ⟨y, hy⟩ := hall
    have hyall : ∀ k, I.resp k t = some y := by
      intro k
      have hfull : (univ.filter fun k => I.resp k t = some y) = univ := by
        apply eq_univ_of_card
        have := votes_le_card I univ t y
        rw [card_univ, Fintype.card_fin] at this
        rw [Fintype.card_fin]
        unfold votes at hy this
        omega
      have hk : k ∈ (univ.filter fun k => I.resp k t = some y) := by rw [hfull]; exact mem_univ k
      exact (mem_filter.mp hk).2
    have hvS : n ≤ votes I S t y := by
      unfold votes
      rw [filter_true_of_mem (fun k _ => hyall k)]
      exact hnS
    rw [out_eq_some I hn hvS] at ht
    rw [out_eq_some I hK2 hy] at hne
    exact hne ht.2
  · exact hne (by rw [out_eq_bench I hall]; rfl)

end Marginal

end CertifiedEnsembles
