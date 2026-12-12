import CertifiedEnsembles.Basic

/-!
# Uniformly random orders of a finite population

A random order of `T` queries is a uniformly random permutation `σ` of `Fin T`; position `t` holds
query `σ t`. This file proves the two facts about such orders that the paper uses:

* `card_shift_le`: conditional on the queries at the first `a` positions, the queries at the
  later positions are a uniformly random order of the remaining population (proof of Lemma A.2);
* `urnProb_eq`: the law of the first `m` values of a two-valued population, as a product of the
  conditional probabilities `(N - V_s)/(T - s)` (proof of Lemma A.5(4)).
-/

open Real Finset

namespace CertifiedEnsembles

/-- The values of a population in the order `σ`, extended by `0` beyond the end. -/
def seqOf {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (t : ℕ) : ℝ :=
  if h : t < N then x (σ ⟨t, h⟩) else 0

open Classical in
/-- The probability of an event under the uniformly random order. -/
noncomputable def uprob {T : ℕ} (S : Equiv.Perm (Fin T) → Prop) : ℝ :=
  ((Finset.univ.filter S).card : ℝ) / T.factorial

/-- The population mean does not depend on the order. -/
theorem avg_seqOf {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    avg (seqOf x σ) 0 N = (∑ q, x q) / N := by
  unfold avg
  congr 1
  · rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range]
    simp only [zero_add, Nat.sub_zero]
    unfold seqOf
    rw [Finset.sum_congr rfl (fun (i : Fin N) _ => dif_pos i.isLt)]
    exact Equiv.sum_comp σ x
  · simp

namespace SamplingAux

/-- Counting the permutations of `Fin (n+1)` by the query `p` at position `0`: by
`Equiv.Perm.decomposeFin`, the permutation `decomposeFin.symm (p, e)` holds `p` at position `0` and
`swap 0 p (e k).succ` at position `k + 1`. -/
theorem card_filter_perm_succ {n : ℕ} (S : Equiv.Perm (Fin (n + 1)) → Prop) [DecidablePred S] :
    (Finset.univ.filter S).card =
      ∑ p : Fin (n + 1), (Finset.univ.filter
        (fun e : Equiv.Perm (Fin n) => S (Equiv.Perm.decomposeFin.symm (p, e)))).card := by
  rw [Finset.card_filter, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.card_filter]

/-- The positions `1, 2, …` of the order `decomposeFin.symm (p, e)` are the order `e` of the
population `k ↦ x (swap 0 p k.succ)` of the queries other than `p`. -/
theorem seqOf_decomposeFin_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (j : ℕ) :
    seqOf x (Equiv.Perm.decomposeFin.symm (p, e)) (j + 1) =
      seqOf (fun k => x (Equiv.swap 0 p k.succ)) e j := by
  unfold seqOf
  by_cases hj : j < n
  · rw [dif_pos (by omega : j + 1 < n + 1), dif_pos hj]
    have : (⟨j + 1, (by omega : j + 1 < n + 1)⟩ : Fin (n + 1)) = (⟨j, hj⟩ : Fin n).succ := rfl
    rw [this, Equiv.Perm.decomposeFin_symm_apply_succ]
  · rw [dif_neg (by omega), dif_neg hj]

/-- The queries `swap 0 p (k+1)`, `k < n`, are the queries other than `p`. -/
theorem card_true_swap {n : ℕ} (x : Fin (n + 1) → Bool) (p : Fin (n + 1)) :
    (Finset.univ.filter (fun k : Fin n => x (Equiv.swap 0 p k.succ) = true)).card
      + (if x p = true then 1 else 0)
      = (Finset.univ.filter (fun q => x q = true)).card := by
  rw [Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (Equiv.swap (0 : Fin (n + 1)) p), Fin.sum_univ_succ]
  simp only [Equiv.swap_apply_left]
  ring

end SamplingAux

open SamplingAux

open Classical in
/-- Conditioning on the first `a` positions: if every population of size `N = T - a` drawn from
the values of `x` satisfies a bound on the number of orders under which `Bad` holds, then so do
the values at positions `a, a+1, …` of a uniformly random order of `x`. -/
theorem card_shift_le (a : ℕ) {T : ℕ} (x : Fin T → ℝ) (Bad : (ℕ → ℝ) → Prop) (c : ℝ)
    (haT : a ≤ T)
    (h : ∀ (N : ℕ) (y : Fin N → ℝ), N + a = T → (∀ k, ∃ q, y k = x q) →
      (((Finset.univ.filter (fun τ : Equiv.Perm (Fin N) => Bad (seqOf y τ))).card : ℝ)
        ≤ c * N.factorial)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) => Bad (fun k => seqOf x σ (a + k)))).card
        : ℝ) ≤ c * T.factorial := by
  induction a generalizing T x with
  | zero =>
    have h0 := h T x (by simp) (fun k => ⟨k, rfl⟩)
    simpa using h0
  | succ a ih =>
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    rw [card_filter_perm_succ]
    push_cast
    calc (∑ p : Fin (n + 1), ((Finset.univ.filter (fun e : Equiv.Perm (Fin n) =>
            Bad (fun k => seqOf x (Equiv.Perm.decomposeFin.symm (p, e)) (a + 1 + k)))).card : ℝ))
        ≤ ∑ p : Fin (n + 1), c * n.factorial := by
          apply Finset.sum_le_sum
          intro p _
          -- given the query `p` at position `0`, the later positions are a uniformly random order
          -- of the other queries
          rw [Finset.filter_congr (q := fun e : Equiv.Perm (Fin n) =>
              Bad (fun k => seqOf (fun k => x (Equiv.swap 0 p k.succ)) e (a + k)))
              (fun e _ => by
                have key : (fun k => seqOf x (Equiv.Perm.decomposeFin.symm (p, e)) (a + 1 + k)) =
                    (fun k => seqOf (fun k => x (Equiv.swap 0 p k.succ)) e (a + k)) := by
                  funext k
                  rw [show a + 1 + k = (a + k) + 1 by omega, seqOf_decomposeFin_succ]
                rw [key])]
          apply ih (fun k => x (Equiv.swap 0 p k.succ)) (by omega)
          intro N y hN hy
          apply h N y (by omega)
          intro k
          obtain ⟨q, hq⟩ := hy k
          exact ⟨_, hq⟩
      _ = c * (n + 1).factorial := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.factorial_succ]
          push_cast; ring

/-- The probability that the first `m` draws without replacement from an urn with `N` true and
`T - N` false balls are `w 0, …, w (m-1)`, as the product of the conditional probabilities. -/
noncomputable def urnProb : ℕ → ℕ → ℕ → (ℕ → Bool) → ℝ
  | 0, _, _, _ => 1
  | m + 1, N, T, w =>
      (if w 0 then (N : ℝ) / T else ((T : ℝ) - N) / T) *
        urnProb m (if w 0 then N - 1 else N) (T - 1) (fun k => w (k + 1))

open Classical in
/-- The first `m` values of a uniformly random order of a two-valued population with `N` true values
have the law `urnProb`. -/
theorem urnProb_eq {T : ℕ} (x : Fin T → Bool) (w : ℕ → Bool) (m : ℕ) (hm : m ≤ T) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        ∀ t (ht : t < m), x (σ ⟨t, by omega⟩) = w t)).card : ℝ) / T.factorial
      = urnProb m (Finset.univ.filter (fun q => x q = true)).card T w := by
  induction m generalizing T x w with
  | zero =>
    simp [urnProb, Fintype.card_perm, Nat.factorial_ne_zero]
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    set N := (Finset.univ.filter (fun q => x q = true)).card with hN
    set N' := if w 0 = true then N - 1 else N with hN'
    set u := urnProb m N' n (fun k => w (k + 1)) with hu
    -- given the query `p` at position `0`, the later positions are a uniformly random order of the
    -- other queries, among which `N'` are true if `x p = w 0`
    have hinner : ∀ p : Fin (n + 1), ((Finset.univ.filter (fun e : Equiv.Perm (Fin n) =>
        ∀ t (ht : t < m + 1), x (Equiv.Perm.decomposeFin.symm (p, e) ⟨t, by omega⟩) = w t)).card
          : ℝ) = if x p = w 0 then (n.factorial : ℝ) * u else 0 := by
      intro p
      split_ifs with hp
      · have hcnt : (Finset.univ.filter
            (fun k : Fin n => x (Equiv.swap 0 p k.succ) = true)).card = N' := by
          have := card_true_swap x p
          rw [← hN, hp] at this
          rw [hN']
          rcases hw : w 0 with _ | _ <;> simp [hw] at this ⊢ <;> omega
        have h1 := ih (fun k => x (Equiv.swap 0 p k.succ)) (fun k => w (k + 1)) (by omega)
        rw [hcnt, ← hu] at h1
        rw [← h1]
        have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        field_simp
        congr 2
        apply Finset.filter_congr
        intro e _
        constructor
        · intro H t ht
          have := H (t + 1) (by omega)
          rw [show (⟨t + 1, (by omega : t + 1 < n + 1)⟩ : Fin (n + 1))
              = (⟨t, (by omega : t < n)⟩ : Fin n).succ from rfl,
            Equiv.Perm.decomposeFin_symm_apply_succ] at this
          exact this
        · intro H t ht
          cases t with
          | zero =>
            rw [show (⟨0, (by omega : 0 < n + 1)⟩ : Fin (n + 1)) = 0 from rfl,
              Equiv.Perm.decomposeFin_symm_apply_zero]
            exact hp
          | succ t =>
            have := H t (by omega)
            rw [show (⟨t + 1, (by omega : t + 1 < n + 1)⟩ : Fin (n + 1))
                = (⟨t, (by omega : t < n)⟩ : Fin n).succ from rfl,
              Equiv.Perm.decomposeFin_symm_apply_succ]
            exact this
      · simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ H
        apply hp
        have := H 0 (by omega)
        rwa [show (⟨0, (by omega : 0 < n + 1)⟩ : Fin (n + 1)) = 0 from rfl,
          Equiv.Perm.decomposeFin_symm_apply_zero] at this
    rw [card_filter_perm_succ, Nat.cast_sum, Finset.sum_congr rfl (fun p _ => hinner p),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- the number of queries with the value `w 0`
    have hcount : ((Finset.univ.filter (fun p : Fin (n + 1) => x p = w 0)).card : ℝ)
        = if w 0 = true then (N : ℝ) else ((n + 1 : ℕ) : ℝ) - N := by
      cases hw : w 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (n + 1)))) (fun q => x q = true)
        rw [Finset.card_univ, Fintype.card_fin] at this
        have h2 : (Finset.univ.filter (fun q => ¬ x q = true))
            = Finset.univ.filter (fun p : Fin (n + 1) => x p = false) := by
          apply Finset.filter_congr
          intro q _
          simp
        rw [h2] at this
        rw [hN]
        have h3 : ((Finset.univ.filter (fun q => x q = true)).card : ℝ)
            + ((Finset.univ.filter (fun p : Fin (n + 1) => x p = false)).card : ℝ)
            = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      · simp [hN]
    rw [hcount, urnProb, Nat.add_sub_cancel, ← hu, Nat.factorial_succ]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    push_cast
    split_ifs <;> field_simp

end CertifiedEnsembles
