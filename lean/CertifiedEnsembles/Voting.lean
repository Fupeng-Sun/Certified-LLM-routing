import Mathlib

/-!
# Lemma 1: sequential execution of an ensemble

An ensemble `e = (𝓢, n)` with `|𝓢| = S` members and threshold `n ∈ {⌊S/2⌋ + 1, …, S}` (that is,
`S < 2n` and `n ≤ S`) calls its members one at a time in a fixed order. Member `r` (the `r`-th
member in this order) answers `ans r`, where `none` is an invalid response, and its call costs
`cost r ≥ 0`. The execution stops as soon as some answer has `n` votes or no answer can still reach
`n` votes (A.6), and it falls back to the benchmark model, at cost `c₀`, if no answer has `n` votes.

`Voting.lemma1` proves Lemma 1 for labels. For free text, `FreeText` groups the answers by a judge
in the order of the calls, as in Section 2, and shows that the group of a member depends only on
the answers of the members called so far; the groups then play the role of the labels, so that
Lemma 1 applies to them (`FreeText.lemma1`).
-/

open Finset

namespace CertifiedEnsembles

namespace Voting

variable {Y : Type*}

/-- The number of votes for `y` among the first `ℓ` members. -/
noncomputable def votes {S : ℕ} (ans : Fin S → Option Y) (ℓ : ℕ) (y : Y) : ℕ := by
  classical exact (Finset.univ.filter (fun r : Fin S => r.val < ℓ ∧ ans r = some y)).card

/-- After `ℓ` members, some answer has `n` votes or no answer can still reach `n` votes. -/
def decided {S : ℕ} (ans : Fin S → Option Y) (n ℓ : ℕ) : Prop :=
  (∃ y, n ≤ votes ans ℓ y) ∨ (∀ y, votes ans ℓ y + (S - ℓ) < n)

open Classical in
/-- The number `ℓ_{et}` of members that the sequential execution calls (A.6). -/
noncomputable def stopIndex {S : ℕ} (ans : Fin S → Option Y) (n : ℕ) : ℕ :=
  if h : ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ S ∧ decided ans n ℓ then Nat.find h else S

open Classical in
/-- The answer after the first `ℓ` members: `some y` if `y` has `n` votes, and `none` (fallback,
the ensemble returns the answer of the benchmark model) otherwise. -/
noncomputable def outcome {S : ℕ} (ans : Fin S → Option Y) (n ℓ : ℕ) : Option Y :=
  if h : ∃ y, n ≤ votes ans ℓ y then some (Classical.choose h) else none

/-- The answer of the execution that calls all members, `none` meaning fallback (A.5). -/
noncomputable def fullOutcome {S : ℕ} (ans : Fin S → Option Y) (n : ℕ) : Option Y :=
  outcome ans n S

/-- The answer of the sequential execution. -/
noncomputable def seqOutcome {S : ℕ} (ans : Fin S → Option Y) (n : ℕ) : Option Y :=
  outcome ans n (stopIndex ans n)

/-- The cost of calling all members, plus the benchmark model in case of a fallback. -/
noncomputable def fullCost {S : ℕ} (ans : Fin S → Option Y) (n : ℕ) (cost : Fin S → ℝ)
    (c₀ : ℝ) : ℝ :=
  ∑ r, cost r + if fullOutcome ans n = none then c₀ else 0

/-- The cost (A.7) of the sequential execution. -/
noncomputable def seqCost {S : ℕ} (ans : Fin S → Option Y) (n : ℕ) (cost : Fin S → ℝ)
    (c₀ : ℝ) : ℝ := by
  classical exact
    ∑ r ∈ Finset.univ.filter (fun r : Fin S => r.val < stopIndex ans n), cost r
      + if seqOutcome ans n = none then c₀ else 0

namespace VotingAux

/-- The members among the first `ℓ` that vote for `y`; `votes` is its cardinality. -/
noncomputable def vset {S : ℕ} (ans : Fin S → Option Y) (ℓ : ℕ) (y : Y) : Finset (Fin S) := by
  classical exact Finset.univ.filter (fun r : Fin S => r.val < ℓ ∧ ans r = some y)

theorem votes_eq_card {S : ℕ} (ans : Fin S → Option Y) (ℓ : ℕ) (y : Y) :
    votes ans ℓ y = (vset ans ℓ y).card := rfl

theorem mem_vset {S : ℕ} {ans : Fin S → Option Y} {ℓ : ℕ} {y : Y} {r : Fin S} :
    r ∈ vset ans ℓ y ↔ r.val < ℓ ∧ ans r = some y := by
  unfold vset
  simp

/-- The vote counts are nondecreasing in the number of members called. -/
theorem votes_mono {S : ℕ} (ans : Fin S → Option Y) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (y : Y) :
    votes ans ℓ y ≤ votes ans ℓ' y := by
  rw [votes_eq_card, votes_eq_card]
  apply Finset.card_le_card
  intro r hr
  rw [mem_vset] at hr ⊢
  exact ⟨lt_of_lt_of_le hr.1 h, hr.2⟩

/-- At most `ℓ` votes after `ℓ` members. -/
theorem votes_le {S : ℕ} (ans : Fin S → Option Y) (ℓ : ℕ) (y : Y) : votes ans ℓ y ≤ ℓ := by
  rw [votes_eq_card]
  calc (vset ans ℓ y).card ≤ (Finset.range ℓ).card := by
        apply Finset.card_le_card_of_injOn (fun r => r.val)
        · intro r hr
          rw [Finset.mem_coe, mem_vset] at hr
          simpa using hr.1
        · intro a _ b _ hab
          exact Fin.ext hab
    _ = ℓ := Finset.card_range ℓ

/-- The vote counts grow by at most one with each additional member. -/
theorem votes_le_add {S : ℕ} (ans : Fin S → Option Y) (ℓ ℓ' : ℕ) (y : Y) :
    votes ans ℓ' y ≤ votes ans ℓ y + (ℓ' - ℓ) := by
  classical
  rw [votes_eq_card, votes_eq_card]
  calc (vset ans ℓ' y).card
        ≤ (vset ans ℓ y ∪ Finset.univ.filter (fun r : Fin S => ℓ ≤ r.val ∧ r.val < ℓ')).card := by
        apply Finset.card_le_card
        intro r hr
        rw [mem_vset] at hr
        rw [Finset.mem_union, mem_vset, Finset.mem_filter]
        by_cases h : r.val < ℓ
        · exact Or.inl ⟨h, hr.2⟩
        · exact Or.inr ⟨Finset.mem_univ _, by omega, hr.1⟩
    _ ≤ (vset ans ℓ y).card + (Finset.univ.filter (fun r : Fin S => ℓ ≤ r.val ∧ r.val < ℓ')).card :=
        Finset.card_union_le _ _
    _ ≤ (vset ans ℓ y).card + (ℓ' - ℓ) := by
        gcongr
        calc _ ≤ (Finset.Ico ℓ ℓ').card := by
              apply Finset.card_le_card_of_injOn (fun r => r.val)
              · intro r hr
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr
                simpa using hr
              · intro a _ b _ hab
                exact Fin.ext hab
          _ = ℓ' - ℓ := Nat.card_Ico ℓ ℓ'

/-- After all `S` members, one of the two stopping conditions holds. -/
theorem decided_S {S n : ℕ} (ans : Fin S → Option Y) : decided ans n S := by
  by_cases h : ∃ y, n ≤ votes ans S y
  · exact Or.inl h
  · right
    intro y
    have := not_exists.mp h y
    omega

open Classical in
theorem stopIndex_spec {S n : ℕ} (ans : Fin S → Option Y)
    (h : ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ S ∧ decided ans n ℓ) :
    1 ≤ stopIndex ans n ∧ stopIndex ans n ≤ S ∧ decided ans n (stopIndex ans n) := by
  unfold stopIndex
  rw [dif_pos h]
  exact Nat.find_spec h

theorem outcome_eq_none {S n ℓ : ℕ} (ans : Fin S → Option Y) (h : ∀ y, votes ans ℓ y < n) :
    outcome ans n ℓ = none := by
  have h' : ¬ ∃ y, n ≤ votes ans ℓ y := by
    rintro ⟨y, hy⟩
    exact absurd (h y) (not_lt.mpr hy)
  unfold outcome
  rw [dif_neg h']

end VotingAux

variable {S n : ℕ} (ans : Fin S → Option Y)

/-- Since `S < 2n`, at most one answer has `n` votes after any number of members. -/
theorem votes_unique (hn : S < 2 * n) {ℓ : ℕ} {y y' : Y} (hy : n ≤ votes ans ℓ y)
    (hy' : n ≤ votes ans ℓ y') : y = y' := by
  classical
  by_contra hne
  rw [VotingAux.votes_eq_card] at hy hy'
  have hdisj : Disjoint (VotingAux.vset ans ℓ y) (VotingAux.vset ans ℓ y') := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    rw [VotingAux.mem_vset] at h1 h2
    exact hne (Option.some_injective _ (h1.2.symm.trans h2.2))
  have h1 := Finset.card_union_of_disjoint hdisj
  have h2 := Finset.card_le_univ (VotingAux.vset ans ℓ y ∪ VotingAux.vset ans ℓ y')
  rw [Fintype.card_fin] at h2
  omega

/-- The two stopping conditions exclude each other for `ℓ ≤ S`. -/
theorem decided_exclusive {ℓ : ℕ} (hℓ : ℓ ≤ S) :
    ¬ ((∃ y, n ≤ votes ans ℓ y) ∧ (∀ y, votes ans ℓ y + (S - ℓ) < n)) := by
  rintro ⟨⟨y, hy⟩, hall⟩
  have := hall y
  omega

namespace VotingAux

theorem outcome_eq_some {ℓ : ℕ} (hn : S < 2 * n) {y : Y} (hy : n ≤ votes ans ℓ y) :
    outcome ans n ℓ = some y := by
  have h : ∃ y, n ≤ votes ans ℓ y := ⟨y, hy⟩
  unfold outcome
  rw [dif_pos h]
  congr 1
  exact votes_unique ans hn (Classical.choose_spec h) hy

/-- **Lemma 1** without the lower bound on the number of members called, which needs a label. -/
theorem lemma1_core (hS : 1 ≤ S) (hn : S < 2 * n) (cost : Fin S → ℝ)
    (hcost : ∀ r, 0 ≤ cost r) (c₀ : ℝ) :
    decided ans n (stopIndex ans n) ∧ 1 ≤ stopIndex ans n ∧ stopIndex ans n ≤ S ∧
      seqOutcome ans n = fullOutcome ans n ∧
      seqCost ans n cost c₀ ≤ fullCost ans n cost c₀ := by
  obtain ⟨h1, h2, hdec⟩ := stopIndex_spec ans ⟨S, hS, le_rfl, decided_S ans⟩
  have hout : seqOutcome ans n = fullOutcome ans n := by
    unfold seqOutcome fullOutcome
    rcases hdec with ⟨y, hy⟩ | hall
    · rw [outcome_eq_some ans hn hy, outcome_eq_some ans hn (hy.trans (votes_mono ans h2 y))]
    · have hS' : ∀ y, votes ans S y < n := fun y => by
        have := hall y
        have := votes_le_add ans (stopIndex ans n) S y
        omega
      rw [outcome_eq_none ans (fun y => by have := hall y; omega), outcome_eq_none ans hS']
  refine ⟨hdec, h1, h2, hout, ?_⟩
  unfold seqCost fullCost
  rw [hout]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun r _ _ => hcost r)) le_rfl

/-- If at least one label exists, the execution calls at least `S - n + 1` members. -/
theorem le_of_decided [Nonempty Y] (hn : S < 2 * n) (hnS : n ≤ S) {ℓ : ℕ}
    (hdec : decided ans n ℓ) : S - n + 1 ≤ ℓ := by
  rcases hdec with ⟨y, hy⟩ | hall
  · have := votes_le ans ℓ y
    omega
  · obtain ⟨y⟩ := ‹Nonempty Y›
    have := hall y
    omega

/-- **Lemma 1** for a nonempty set of labels. -/
theorem lemma1_of_nonempty [Nonempty Y] (hS : 1 ≤ S) (hn : S < 2 * n) (hnS : n ≤ S)
    (cost : Fin S → ℝ) (hcost : ∀ r, 0 ≤ cost r) (c₀ : ℝ) :
    decided ans n (stopIndex ans n) ∧
      S - n + 1 ≤ stopIndex ans n ∧ stopIndex ans n ≤ S ∧
      seqOutcome ans n = fullOutcome ans n ∧
      seqCost ans n cost c₀ ≤ fullCost ans n cost c₀ := by
  obtain ⟨hdec, -, h2, hout, hc⟩ := lemma1_core ans hS hn cost hcost c₀
  exact ⟨hdec, le_of_decided ans hn hnS hdec, h2, hout, hc⟩

end VotingAux

/-- **Lemma 1.** For a nonempty set of labels, `S ≥ 1` members and a threshold with
`S < 2n ≤ 2S`, the sequential execution is well defined and calls between `S - n + 1` and `S`
members, it returns the same answer as the execution that calls all members and falls back on the
same queries, and its cost is at most the cost of calling all members. The paper assumes a
nonempty set of labels (Appendix A.2); without this assumption the lower bound `S - n + 1` fails, since with
no labels the execution may stop after one member. -/
theorem lemma1 [Nonempty Y] (hS : 1 ≤ S) (hn : S < 2 * n) (hnS : n ≤ S) (cost : Fin S → ℝ)
    (hcost : ∀ r, 0 ≤ cost r) (c₀ : ℝ) :
    decided ans n (stopIndex ans n) ∧
      S - n + 1 ≤ stopIndex ans n ∧ stopIndex ans n ≤ S ∧
      seqOutcome ans n = fullOutcome ans n ∧
      seqCost ans n cost c₀ ≤ fullCost ans n cost c₀ :=
  VotingAux.lemma1_of_nonempty ans hS hn hnS cost hcost c₀

/-- The sequential execution depends only on the answers and the costs on the query: two queries
with the same answers and costs have the same answer and cost (it is a function of them). -/
theorem seq_congr {ans ans' : Fin S → Option Y} (h : ans = ans') (cost cost' : Fin S → ℝ)
    (hc : cost = cost') (c₀ : ℝ) :
    seqOutcome ans n = seqOutcome ans' n ∧ seqCost ans n cost c₀ = seqCost ans' n cost' c₀ := by
  subst h; subst hc; exact ⟨rfl, rfl⟩

end Voting

namespace FreeText

variable {A : Type*}

/-- One step of the grouping of Section 2: the answer `x` is compared with the first answer `rep`
of every group formed so far, by the judge `judge rep x`, and it joins the earliest group whose
first answer means the same thing; otherwise it opens a new group. Returns the index of its group
and the updated list of first answers. -/
def joinGroup (judge : A → A → Bool) (reps : List A) (x : A) : ℕ × List A :=
  match reps.findIdx? (fun rep => judge rep x) with
  | some g => (g, reps)
  | none => (reps.length, reps ++ [x])

/-- The number of decisions of the judge when the answer `x` is grouped. -/
def judgeCalls (judge : A → A → Bool) (reps : List A) (x : A) : ℕ :=
  match reps.findIdx? (fun rep => judge rep x) with
  | some g => g + 1
  | none => reps.length

/-- The first answers of the groups and the groups of the members after the first `ℓ` members
(`none` for an invalid response or a member not yet called). -/
def groupState (judge : A → A → Bool) (ans : ℕ → Option A) : ℕ → List A × (ℕ → Option ℕ)
  | 0 => ([], fun _ => none)
  | ℓ + 1 =>
      let st := groupState judge ans ℓ
      match ans ℓ with
      | none => st
      | some x =>
          let jg := joinGroup judge st.1 x
          (jg.2, Function.update st.2 ℓ (some jg.1))

/-- The group of member `r` once all `S` members have been grouped. -/
def groupOf (judge : A → A → Bool) (ans : ℕ → Option A) (S r : ℕ) : Option ℕ :=
  (groupState judge ans S).2 r

namespace FreeTextAux

theorem groupState_succ_none (judge : A → A → Bool) (ans : ℕ → Option A) {k : ℕ}
    (h : ans k = none) : groupState judge ans (k + 1) = groupState judge ans k := by
  rw [groupState, h]

theorem groupState_succ_some (judge : A → A → Bool) (ans : ℕ → Option A) {k : ℕ} {x : A}
    (h : ans k = some x) :
    groupState judge ans (k + 1) =
      ((joinGroup judge (groupState judge ans k).1 x).2,
        Function.update (groupState judge ans k).2 k
          (some (joinGroup judge (groupState judge ans k).1 x).1)) := by
  rw [groupState, h]

/-- Members that have not been called yet have no group. -/
theorem groupState_none_of_le (judge : A → A → Bool) (ans : ℕ → Option A) {ℓ r : ℕ}
    (h : ℓ ≤ r) : (groupState judge ans ℓ).2 r = none := by
  induction ℓ with
  | zero => rfl
  | succ k ih =>
    cases hc : ans k with
    | none =>
      rw [groupState_succ_none judge ans hc]
      exact ih (by omega)
    | some x =>
      rw [groupState_succ_some judge ans hc]
      dsimp only
      rw [Function.update_of_ne (show r ≠ k by omega)]
      exact ih (by omega)

theorem joinGroup_spec (judge : A → A → Bool) (reps : List A) (x : A) :
    (joinGroup judge reps x).2.length ≤ reps.length + 1 ∧
      ∀ rep ∈ (joinGroup judge reps x).2, rep ∈ reps ∨ rep = x := by
  unfold joinGroup
  split
  · exact ⟨by simp, fun rep h => Or.inl h⟩
  · refine ⟨by simp, fun rep h => ?_⟩
    simpa using h

theorem judgeCalls_le_length (judge : A → A → Bool) (reps : List A) (x : A) :
    judgeCalls judge reps x ≤ reps.length := by
  unfold judgeCalls
  split
  · rename_i g hg
    rw [List.findIdx?_eq_some_iff_findIdx_eq] at hg
    omega
  · exact le_rfl

/-- After `r` members there are at most `r` groups, and the first answer of every group is the
answer of one of these members. -/
theorem groupState_fst (judge : A → A → Bool) (ans : ℕ → Option A) (r : ℕ) :
    (groupState judge ans r).1.length ≤ r ∧
      ∀ rep ∈ (groupState judge ans r).1, ∃ k < r, ans k = some rep := by
  induction r with
  | zero => simp [groupState]
  | succ k ih =>
    cases hc : ans k with
    | none =>
      rw [groupState_succ_none judge ans hc]
      refine ⟨by omega, fun rep hrep => ?_⟩
      obtain ⟨j, hj, hj'⟩ := ih.2 rep hrep
      exact ⟨j, by omega, hj'⟩
    | some x =>
      rw [groupState_succ_some judge ans hc]
      dsimp only
      obtain ⟨hlen, hmem⟩ := joinGroup_spec judge (groupState judge ans k).1 x
      refine ⟨by omega, fun rep hrep => ?_⟩
      rcases hmem rep hrep with h | h
      · obtain ⟨j, hj, hj'⟩ := ih.2 rep h
        exact ⟨j, by omega, hj'⟩
      · exact ⟨k, by omega, by rw [h]; exact hc⟩

end FreeTextAux

/-- The group of member `r` is fixed once it has been called: it does not change when later
members are grouped. -/
theorem groupState_stable (judge : A → A → Bool) (ans : ℕ → Option A) {r ℓ ℓ' : ℕ} (hr : r < ℓ)
    (hℓ : ℓ ≤ ℓ') : (groupState judge ans ℓ').2 r = (groupState judge ans ℓ).2 r := by
  induction ℓ', hℓ using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    cases hc : ans k with
    | none => rw [FreeTextAux.groupState_succ_none judge ans hc]
    | some x =>
      rw [FreeTextAux.groupState_succ_some judge ans hc]
      exact Function.update_of_ne (by omega) _ _

/-- The groups formed by the first `ℓ` members depend only on their answers. -/
theorem groupState_prefix (judge : A → A → Bool) {ans ans' : ℕ → Option A} {ℓ : ℕ}
    (h : ∀ k < ℓ, ans k = ans' k) : groupState judge ans ℓ = groupState judge ans' ℓ := by
  induction ℓ with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have hk := h k (by omega)
    cases hc : ans k with
    | none =>
      rw [FreeTextAux.groupState_succ_none judge ans hc,
        FreeTextAux.groupState_succ_none judge ans' (hk.symm.trans hc), ih']
    | some x =>
      rw [FreeTextAux.groupState_succ_some judge ans hc,
        FreeTextAux.groupState_succ_some judge ans' (hk.symm.trans hc), ih']

/-- The group of member `r < S` depends only on the answers of the members `0, …, r`. -/
theorem groupOf_prefix (judge : A → A → Bool) {ans ans' : ℕ → Option A} {S r : ℕ} (hr : r < S)
    (h : ∀ k ≤ r, ans k = ans' k) : groupOf judge ans S r = groupOf judge ans' S r := by
  unfold groupOf
  rw [groupState_stable judge ans (Nat.lt_succ_self r) hr,
    groupState_stable judge ans' (Nat.lt_succ_self r) hr,
    groupState_prefix judge (fun k hk => h k (Nat.lt_succ_iff.mp hk))]

/-- An invalid response joins no group, and a valid one joins exactly one. -/
theorem groupOf_none_iff (judge : A → A → Bool) (ans : ℕ → Option A) {S r : ℕ} (hr : r < S) :
    groupOf judge ans S r = none ↔ ans r = none := by
  unfold groupOf
  rw [groupState_stable judge ans (Nat.lt_succ_self r) hr]
  cases hc : ans r with
  | none =>
    rw [FreeTextAux.groupState_succ_none judge ans hc]
    simp only [iff_true]
    exact FreeTextAux.groupState_none_of_le judge ans le_rfl
  | some x =>
    rw [FreeTextAux.groupState_succ_some judge ans hc]
    simp

/-- Grouping the answer of member `r` takes at most `r` decisions of the judge, one for each
earlier group, whose first answer is the answer of an earlier member. -/
theorem judgeCalls_le (judge : A → A → Bool) (ans : ℕ → Option A) (r : ℕ) (x : A) :
    judgeCalls judge (groupState judge ans r).1 x ≤ r ∧
      ∀ rep ∈ (groupState judge ans r).1, ∃ k < r, ans k = some rep := by
  obtain ⟨hlen, hmem⟩ := FreeTextAux.groupState_fst judge ans r
  exact ⟨(FreeTextAux.judgeCalls_le_length judge _ x).trans hlen, hmem⟩

/-- **Lemma 1 for free text.** The groups of the members play the role of the labels: the
sequential execution with the group indices as answers satisfies Lemma 1, where the cost of a
member may include the cost of the decisions of the judge on its answer. -/
theorem lemma1 (judge : A → A → Bool) (ans : ℕ → Option A) {S n : ℕ} (hS : 1 ≤ S)
    (hn : S < 2 * n) (hnS : n ≤ S) (cost : Fin S → ℝ) (hcost : ∀ r, 0 ≤ cost r) (c₀ : ℝ) :
    let g : Fin S → Option ℕ := fun r => groupOf judge ans S r
    Voting.decided g n (Voting.stopIndex g n) ∧
      S - n + 1 ≤ Voting.stopIndex g n ∧ Voting.stopIndex g n ≤ S ∧
      Voting.seqOutcome g n = Voting.fullOutcome g n ∧
      Voting.seqCost g n cost c₀ ≤ Voting.fullCost g n cost c₀ := by
  intro g
  exact Voting.VotingAux.lemma1_of_nonempty g hS hn hnS cost hcost c₀

end FreeText

end CertifiedEnsembles
