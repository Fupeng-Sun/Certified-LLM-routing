import CertifiedEnsembles.Sampling
import CertifiedEnsembles.FiniteRegret
import CertifiedEnsembles.Separated

/-!
# The finite stream under a uniformly random order

The population of a finite stream, the empirical Bernstein–Serfling inequality of Bardenet and
Maillard (2015) as a hypothesis (`EBSInequality`, Lemma A.1), Lemma A.2 (the probability of the
events `𝒢` and `𝒢ᵃ`), and Theorems 1, 2 and 3 as statements about the random order.
-/

open Real Finset

namespace CertifiedEnsembles

/-- **Lemma A.1**, Theorem 4.3 of Bardenet and Maillard (2015), Bernoulli 21(3), 1361–1385: for a
population of `N ≥ 2` values in `[lo, hi]`, a sample of the first `1 ≤ n ≤ N` positions of a
uniformly random order and `η ∈ (0,1)`, the population mean falls below
`ξ̄ - σ̂ √(2ρ(n,N) log(1/η)/n) - κ (hi - lo) log(1/η)/n` for at most a fraction `5η` of the orders.
This cited result is a hypothesis of the theorems below. -/
def EBSInequality : Prop :=
  ∀ (N : ℕ) (x : Fin N → ℝ) (lo hi : ℝ) (n : ℕ) (η : ℝ),
    2 ≤ N → 1 ≤ n → n ≤ N → (∀ k, lo ≤ x k ∧ x k ≤ hi) → 0 < η → η < 1 →
    (((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        avg (seqOf x σ) 0 N <
          avg (seqOf x σ) 0 n
            - Real.sqrt (svar (seqOf x σ) 0 n) * Real.sqrt (2 * rho n N * Real.log (1 / η) / n)
            - kappa * (hi - lo) * Real.log (1 / η) / n)).card : ℝ) ≤ 5 * η * N.factorial)

/-- The population of a finite stream: the agreement indicator and the cost of the sequential
execution of every ensemble and the full-observation cost of every query, before the order is
drawn (Lemma 1 makes these fixed attributes of the queries). -/
structure Population (E : Type*) (T : ℕ) where
  triv : E
  a : E → Fin T → ℝ
  c : E → Fin T → ℝ
  call : Fin T → ℝ

/-- The constants and checkpoints fixed in advance. -/
structure Params where
  R : ℕ
  m : ℕ → ℕ
  J : ℕ → Finset ℕ
  α : ℝ
  D : ℝ
  cmax : ℝ

/-! ## Auxiliary results

Counting arguments for the uniformly random order, and Lemma A.1 in the forms used below: the
lower and the upper tail, with the sample variance replaced by its largest possible value, and for
the block of positions `a, …, c - 1` as a sample from the remaining population `a, …, T - 1`
(by `card_shift_le`). -/

namespace FiniteProbAux

/-! ### Counting lemmas -/

/-- If `p` implies `q`, then the bound on the number of points satisfying `q` holds for `p`. -/
theorem card_le_of_imp {α : Type*} [Fintype α] {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ a, p a → q a) {c : ℝ}
    (hq : ((Finset.univ.filter q).card : ℝ) ≤ c) :
    ((Finset.univ.filter p).card : ℝ) ≤ c := by
  refine le_trans ?_ hq
  exact_mod_cast Finset.card_le_card (fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact h a ha)

/-- The union bound for two events. -/
theorem card_le_of_imp_or {α : Type*} [Fintype α] [DecidableEq α] {p q r : α → Prop}
    [DecidablePred p] [DecidablePred q] [DecidablePred r] (h : ∀ a, p a → q a ∨ r a) {c d : ℝ}
    (hq : ((Finset.univ.filter q).card : ℝ) ≤ c) (hr : ((Finset.univ.filter r).card : ℝ) ≤ d) :
    ((Finset.univ.filter p).card : ℝ) ≤ c + d := by
  have hsub : Finset.univ.filter p ⊆ Finset.univ.filter q ∪ Finset.univ.filter r := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
    exact h a ha
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.univ.filter q) (Finset.univ.filter r)
  have h3 : ((Finset.univ.filter p).card : ℝ)
      ≤ (Finset.univ.filter q).card + (Finset.univ.filter r).card := by
    exact_mod_cast h1.trans h2
  linarith

/-- The union bound over a finite index set. -/
theorem card_le_of_imp_exists {α ι : Type*} [Fintype α] [DecidableEq α] {p : α → Prop}
    [DecidablePred p] {q : ι → α → Prop} [∀ i, DecidablePred (q i)] (s : Finset ι) {c : ι → ℝ}
    (h : ∀ a, p a → ∃ i ∈ s, q i a)
    (hq : ∀ i ∈ s, ((Finset.univ.filter (q i)).card : ℝ) ≤ c i) :
    ((Finset.univ.filter p).card : ℝ) ≤ ∑ i ∈ s, c i := by
  have hsub : Finset.univ.filter p ⊆ s.biUnion (fun i => Finset.univ.filter (q i)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at ha ⊢
    exact h a ha
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((Finset.univ.filter p).card : ℝ)
      ≤ ∑ i ∈ s, ((Finset.univ.filter (q i)).card : ℝ) := by exact_mod_cast h1
  exact h2.trans (Finset.sum_le_sum hq)

open Classical in
/-- If `S` fails for at most `d T!` orders, then `Pr(S) ≥ 1 - d`. -/
theorem one_sub_le_uprob {T : ℕ} (S : Equiv.Perm (Fin T) → Prop) {d : ℝ}
    (h : ((Finset.univ.filter (fun σ => ¬ S σ)).card : ℝ) ≤ d * T.factorial) :
    1 - d ≤ uprob S := by
  unfold uprob
  have hT : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) S
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  have : ((Finset.univ.filter S).card : ℝ)
      + ((Finset.univ.filter (fun σ => ¬ S σ)).card : ℝ) = T.factorial := by
    exact_mod_cast hsum
  rw [le_div_iff₀ hT]
  linarith

/-- `Pr` is monotone. -/
theorem uprob_mono {T : ℕ} {S S' : Equiv.Perm (Fin T) → Prop} (h : ∀ σ, S σ → S' σ) :
    uprob S ≤ uprob S' := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact card_le_of_imp h le_rfl

/-! ### Averages and sample variances -/

/-- Position `t < N` of the order `σ` holds query `σ t`. -/
theorem seqOf_of_lt {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) {t : ℕ} (ht : t < N) :
    seqOf x σ t = x (σ ⟨t, ht⟩) := dif_pos ht

theorem seqOf_neg {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    seqOf (fun q => -x q) σ = fun t => -seqOf x σ t := by
  funext t
  unfold seqOf
  split_ifs <;> simp

theorem seqOf_sub {N : ℕ} (x y : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    seqOf (fun q => x q - y q) σ = fun t => seqOf x σ t - seqOf y σ t := by
  funext t
  unfold seqOf
  split_ifs <;> simp

theorem avg_neg (f : ℕ → ℝ) (lo hi : ℕ) : avg (fun t => -f t) lo hi = -avg f lo hi := by
  unfold avg
  rw [Finset.sum_neg_distrib, neg_div]

theorem svar_neg (f : ℕ → ℝ) (lo hi : ℕ) : svar (fun t => -f t) lo hi = svar f lo hi := by
  unfold svar
  rw [avg_neg]
  congr 1
  funext t
  ring

/-- The average over the positions `a, …, hi - 1`, as an average of the shifted sequence. -/
theorem avg_shift (f : ℕ → ℝ) {a hi : ℕ} (h : a ≤ hi) :
    avg (fun k => f (a + k)) 0 (hi - a) = avg f a hi := by
  unfold avg
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp [Nat.cast_sub h]

/-- The radius in the form of Lemma A.1. -/
theorem rad_eq_sqrt_mul {D s b : ℝ} {n N : ℕ} (hs : 0 ≤ s) :
    rad D s b n N = Real.sqrt s * Real.sqrt (2 * rho n N * D / n) + kappa * b * D / n := by
  unfold rad
  rw [show 2 * rho n N * s * D / n = s * (2 * rho n N * D / n) by ring, Real.sqrt_mul hs]

theorem log_inv_nonneg {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : 0 ≤ Real.log (1 / η) :=
  Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)

/-! ### Consequences of Lemma A.1 -/

/-- Lemma A.1 in terms of the radius: the lower tail. -/
theorem ebs_lower (hEBS : EBSInequality) {N : ℕ} (x : Fin N → ℝ) {lo hi b D η : ℝ} {n : ℕ}
    (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi)
    (hη0 : 0 < η) (hη1 : η < 1) (hb : hi - lo = b) (hD : D = Real.log (1 / η)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        avg (seqOf x σ) 0 N < avg (seqOf x σ) 0 n - rad D (svar (seqOf x σ) 0 n) b n N)).card
          : ℝ) ≤ 5 * η * N.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_) (hEBS N x lo hi n η hN hn1 hnN hx hη0 hη1)
  rw [rad_eq_sqrt_mul (svar_nonneg _ (by omega)), hD, ← hb] at hσ
  linarith

/-- Lemma A.1 in terms of the radius: the upper tail, by Lemma A.1 for `-x`. -/
theorem ebs_upper (hEBS : EBSInequality) {N : ℕ} (x : Fin N → ℝ) {lo hi b D η : ℝ} {n : ℕ}
    (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi)
    (hη0 : 0 < η) (hη1 : η < 1) (hb : hi - lo = b) (hD : D = Real.log (1 / η)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        avg (seqOf x σ) 0 n + rad D (svar (seqOf x σ) 0 n) b n N < avg (seqOf x σ) 0 N)).card
          : ℝ) ≤ 5 * η * N.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (ebs_lower hEBS (fun q => -x q) (lo := -hi) (hi := -lo) (b := b) (n := n) hN hn1 hnN
      (fun k => ⟨by linarith [(hx k).2], by linarith [(hx k).1]⟩) hη0 hη1
      (by rw [← hb]; ring) hD)
  rw [seqOf_neg, avg_neg, avg_neg, svar_neg]
  linarith

/-- The sample variance of values in `[lo, hi]` is at most `(hi - lo)²/4`. -/
theorem svar_seqOf_le {N : ℕ} (x : Fin N → ℝ) {lo hi : ℝ} (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi)
    (σ : Equiv.Perm (Fin N)) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    svar (seqOf x σ) 0 n ≤ (hi - lo) ^ 2 / 4 := by
  apply svar_le_of_mem_Icc (by omega)
  intro t ht
  rw [Finset.mem_Ico] at ht
  rw [seqOf_of_lt x σ (by omega)]
  exact hx _

/-- The lower tail with the sample variance replaced by its largest possible value, which is
valid because `rad` is nondecreasing in its variance argument. -/
theorem ebs_lower_range (hEBS : EBSInequality) {N : ℕ} (x : Fin N → ℝ) {lo hi b D η : ℝ}
    {n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi)
    (hη0 : 0 < η) (hη1 : η < 1) (hb : hi - lo = b) (hD : D = Real.log (1 / η)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        avg (seqOf x σ) 0 N < avg (seqOf x σ) 0 n - rad D (b ^ 2 / 4) b n N)).card
          : ℝ) ≤ 5 * η * N.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_) (ebs_lower hEBS x hN hn1 hnN hx hη0 hη1 hb hD)
  have hv := svar_seqOf_le x hx σ hn1 hnN
  rw [hb] at hv
  have := rad_mono_var (b := b) (hD ▸ log_inv_nonneg hη0 hη1) (rho_nonneg hn1 hnN) hv
  linarith

/-- The upper tail with the sample variance replaced by its largest possible value. -/
theorem ebs_upper_range (hEBS : EBSInequality) {N : ℕ} (x : Fin N → ℝ) {lo hi b D η : ℝ}
    {n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi)
    (hη0 : 0 < η) (hη1 : η < 1) (hb : hi - lo = b) (hD : D = Real.log (1 / η)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        avg (seqOf x σ) 0 n + rad D (b ^ 2 / 4) b n N < avg (seqOf x σ) 0 N)).card
          : ℝ) ≤ 5 * η * N.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_) (ebs_upper hEBS x hN hn1 hnN hx hη0 hη1 hb hD)
  have hv := svar_seqOf_le x hx σ hn1 hnN
  rw [hb] at hv
  have := rad_mono_var (b := b) (hD ▸ log_inv_nonneg hη0 hη1) (rho_nonneg hn1 hnN) hv
  linarith

/-- Lemma A.1 for a block `a, …, c-1` of a uniformly random order, as a sample from the remaining
population `a, …, T-1` (conditioning on the first `a` positions by `card_shift_le`). -/
theorem block_lower (hEBS : EBSInequality) {T : ℕ} (x : Fin T → ℝ) {lo hi b D η : ℝ}
    (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi) {a c : ℕ} (hac : a < c) (hcT : c < T)
    (hη0 : 0 < η) (hη1 : η < 1) (hb : hi - lo = b) (hD : D = Real.log (1 / η)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        avg (seqOf x σ) a T < avg (seqOf x σ) a c - rad D (b ^ 2 / 4) b (c - a) (T - a))).card
          : ℝ) ≤ 5 * η * T.factorial := by
  classical
  have key := card_shift_le a x
    (fun f => avg f 0 (T - a) < avg f 0 (c - a) - rad D (b ^ 2 / 4) b (c - a) (T - a)) (5 * η)
    (by omega) (fun N y hNa hy => by
      have hTa : T - a = N := by omega
      refine card_le_of_imp (fun τ hτ => ?_)
        (ebs_lower_range hEBS y (lo := lo) (hi := hi) (n := c - a) (by omega) (by omega)
          (by omega) (fun k => by obtain ⟨q, hq⟩ := hy k; rw [hq]; exact hx q) hη0 hη1 hb hD)
      simp only [hTa] at hτ
      exact hτ)
  refine card_le_of_imp (fun σ hσ => ?_) key
  simp only
  rw [avg_shift _ (by omega : a ≤ T), avg_shift _ (by omega : a ≤ c)]
  exact hσ

/-- The upper tail of Lemma A.1 for a block, as in `block_lower`. -/
theorem block_upper (hEBS : EBSInequality) {T : ℕ} (x : Fin T → ℝ) {lo hi b D η : ℝ}
    (hx : ∀ k, lo ≤ x k ∧ x k ≤ hi) {a c : ℕ} (hac : a < c) (hcT : c < T)
    (hη0 : 0 < η) (hη1 : η < 1) (hb : hi - lo = b) (hD : D = Real.log (1 / η)) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        avg (seqOf x σ) a c + rad D (b ^ 2 / 4) b (c - a) (T - a) < avg (seqOf x σ) a T)).card
          : ℝ) ≤ 5 * η * T.factorial := by
  classical
  have key := card_shift_le a x
    (fun f => avg f 0 (c - a) + rad D (b ^ 2 / 4) b (c - a) (T - a) < avg f 0 (T - a)) (5 * η)
    (by omega) (fun N y hNa hy => by
      have hTa : T - a = N := by omega
      refine card_le_of_imp (fun τ hτ => ?_)
        (ebs_upper_range hEBS y (lo := lo) (hi := hi) (n := c - a) (by omega) (by omega)
          (by omega) (fun k => by obtain ⟨q, hq⟩ := hy k; rw [hq]; exact hx q) hη0 hη1 hb hD)
      simp only [hTa] at hτ
      exact hτ)
  refine card_le_of_imp (fun σ hσ => ?_) key
  simp only
  rw [avg_shift _ (by omega : a ≤ T), avg_shift _ (by omega : a ≤ c)]
  exact hσ

/-- There are `R(R-1)/2` pairs of checkpoints `1 ≤ i < j ≤ R`. -/
theorem two_mul_sum_Icc_sub (R : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 R, (R - i) = R * (R - 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : ∑ i ∈ Finset.Icc 1 R, (R + 1 - i) = ∑ i ∈ Finset.Icc 1 R, (R - i) + R := by
      rw [Finset.sum_congr rfl (fun i hi => (show R + 1 - i = (R - i) + 1 by
        rw [Finset.mem_Icc] at hi; omega)), Finset.sum_add_distrib, Finset.sum_const,
        Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel]
    rw [this, Nat.sub_self, add_zero, mul_add, ih]
    cases R with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

end FiniteProbAux

namespace Population

variable {E : Type*} [Fintype E] [DecidableEq E] {T : ℕ}

/-- The standing assumptions on the population and the parameters. -/
structure Valid (P : Population E T) (Q : Params) : Prop where
  one_le_R : 1 ≤ Q.R
  m_zero : Q.m 0 = 0
  m_lt : ∀ i < Q.R, Q.m i < Q.m (i + 1)
  m_R_lt : Q.m Q.R < T
  J_sub : ∀ i j, j ∈ Q.J i → i < j ∧ j ≤ Q.R
  α_pos : 0 < Q.α
  α_lt_one : Q.α < 1
  a_bin : ∀ e q, P.a e q = 0 ∨ P.a e q = 1
  a_triv : ∀ q, P.a P.triv q = 1
  c_nonneg : ∀ e q, 0 ≤ P.c e q
  c_le_call : ∀ e q, P.c e q ≤ P.call q
  call_le : ∀ q, P.call q ≤ Q.cmax

/-- The run of the algorithm when the queries arrive in the order `σ`. -/
def run (P : Population E T) (Q : Params) (σ : Equiv.Perm (Fin T)) : FiniteModel E where
  T := T
  R := Q.R
  m := Q.m
  J := Q.J
  α := Q.α
  D := Q.D
  cmax := Q.cmax
  triv := P.triv
  a := fun e => seqOf (P.a e) σ
  c := fun e => seqOf (P.c e) σ
  call := seqOf P.call σ

/-- The confidence budget `D_T = log(5|𝓔|(7R̄ + 3R̄²)/(2δ))` of (8). -/
noncomputable def budget (E : Type*) [Fintype E] (δ : ℝ) (Rbar : ℕ) : ℝ :=
  Real.log (5 * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2) / (2 * δ))

/-! ### Auxiliary results on the runs

The statements (i) and (ii) of `𝒢` for one checkpoint (or pair of checkpoints) and one ensemble,
and the number of orders under which each of them fails. -/

namespace FiniteProbAux

open CertifiedEnsembles.FiniteProbAux

omit [Fintype E] [DecidableEq E]

/-- Statement (i) of `𝒢` at checkpoint `i` for the ensemble `e`. -/
def stmtI (M : FiniteModel E) (i : ℕ) (e : E) : Prop :=
  |M.aHat i e - M.aBar e| ≤ M.radA i e ∧
    |M.cHat i e - M.cBar e| ≤ M.radC i e ∧
    M.oHat i e ≤ M.oBar e + M.radO i e

/-- Statement (ii) of `𝒢` for the checkpoints `i < j` and the ensemble `e`. -/
def stmtII (M : FiniteModel E) (i j : ℕ) (e : E) : Prop :=
  |M.aBlock i j e - M.aRem i e| ≤ rad M.D (1 / 4) 1 (M.m j - M.m i) (M.T - M.m i) ∧
    M.oRem i e - rad M.D (M.cmax ^ 2 / 4) M.cmax (M.m j - M.m i) (M.T - M.m i)
      ≤ M.oBlock i j e

/-- The constants of a run do not depend on the order. -/
theorem run_T (P : Population E T) (Q : Params) (σ : Equiv.Perm (Fin T)) :
    (P.run Q σ).T = T := rfl

theorem run_m (P : Population E T) (Q : Params) (σ : Equiv.Perm (Fin T)) :
    (P.run Q σ).m = Q.m := rfl

theorem run_D (P : Population E T) (Q : Params) (σ : Equiv.Perm (Fin T)) :
    (P.run Q σ).D = Q.D := rfl

theorem run_cmax (P : Population E T) (Q : Params) (σ : Equiv.Perm (Fin T)) :
    (P.run Q σ).cmax = Q.cmax := rfl

/-- The overhead of a run is the population `call - c` in the order `σ`. -/
theorem run_o (P : Population E T) (Q : Params) (σ : Equiv.Perm (Fin T)) (e : E) :
    (P.run Q σ).o e = seqOf (fun q => P.call q - P.c e q) σ := by
  rw [seqOf_sub]
  rfl

variable {P : Population E T} {Q : Params}

/-- The checkpoints increase strictly. -/
theorem m_lt_of_lt (hP : P.Valid Q) {i j : ℕ} (hij : i < j) (hjR : j ≤ Q.R) :
    Q.m i < Q.m j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (hP.m_lt j (by omega))
    · subst h
      exact hP.m_lt i (by omega)

/-- Every checkpoint lies before the end of the stream. -/
theorem m_lt_T (hP : P.Valid Q) {i : ℕ} (hiR : i ≤ Q.R) : Q.m i < T := by
  rcases Nat.lt_or_ge i Q.R with h | h
  · exact lt_trans (m_lt_of_lt hP h le_rfl) hP.m_R_lt
  · rw [show i = Q.R by omega]
    exact hP.m_R_lt

/-- Every checkpoint `i ≥ 1` has explored at least one query. -/
theorem one_le_m (hP : P.Valid Q) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) : 1 ≤ Q.m i := by
  have := m_lt_of_lt hP (by omega : 0 < i) hiR
  rw [hP.m_zero] at this
  omega

/-- The stream has at least two queries (`T > m_R ≥ m_1 ≥ 1`). -/
theorem two_le_T (hP : P.Valid Q) : 2 ≤ T := by
  have h1 := one_le_m hP le_rfl hP.one_le_R
  have h2 := m_lt_T hP hP.one_le_R
  omega

/-- The ranges of the three scores. -/
theorem a_range (hP : P.Valid Q) (e : E) (k : Fin T) : (0 : ℝ) ≤ P.a e k ∧ P.a e k ≤ 1 := by
  rcases hP.a_bin e k with h | h <;> rw [h] <;> norm_num

theorem c_range (hP : P.Valid Q) (e : E) (k : Fin T) : 0 ≤ P.c e k ∧ P.c e k ≤ Q.cmax :=
  ⟨hP.c_nonneg e k, (hP.c_le_call e k).trans (hP.call_le k)⟩

theorem o_range (hP : P.Valid Q) (e : E) (k : Fin T) :
    0 ≤ P.call k - P.c e k ∧ P.call k - P.c e k ≤ Q.cmax := by
  have h1 := hP.c_nonneg e k
  have h2 := hP.c_le_call e k
  have h3 := hP.call_le k
  constructor <;> linarith

/-- The agreement radius uses the sample variance `â(1 - â)` of the binary agreement indicators. -/
theorem run_radA (hP : P.Valid Q) {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R)
    (σ : Equiv.Perm (Fin T)) (e : E) :
    (P.run Q σ).radA i e = rad Q.D (svar (seqOf (P.a e) σ) 0 (Q.m i)) 1 (Q.m i) T := by
  have hm1 := one_le_m hP hi hiR
  have hmT := m_lt_T hP hiR
  show rad Q.D (avg (seqOf (P.a e) σ) 0 (Q.m i) * (1 - avg (seqOf (P.a e) σ) 0 (Q.m i)))
    1 (Q.m i) T = _
  rw [svar_of_binary (by omega)]
  intro t ht
  rw [Finset.mem_Ico] at ht
  rw [seqOf_of_lt _ σ (by omega)]
  exact hP.a_bin _ _

/-- The confidence parameter `η = 2δ/(5|𝓔|(7R̄ + 3R̄²)) ∈ (0, 1)` with `D = log(1/η)`. -/
theorem eta_spec [Fintype E] (hP : P.Valid Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ}
    (hR : Q.R ≤ Rbar) (hD : Q.D = budget E δ Rbar) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ Q.D = Real.log (1 / η) ∧
      5 * η * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2) = 2 * δ := by
  have hE : (1 : ℝ) ≤ Fintype.card E := by
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨P.triv⟩
    exact_mod_cast this
  have hRb : (1 : ℝ) ≤ Rbar := by
    have := hP.one_le_R
    exact_mod_cast this.trans hR
  have hK : (50 : ℝ) ≤ 5 * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2) := by nlinarith
  have hKpos : (0 : ℝ) < 5 * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2) := by linarith
  refine ⟨2 * δ / (5 * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2)), by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_one hKpos]
    linarith
  · rw [hD, budget, one_div_div]
  · field_simp

/-- The confidence budget is positive. -/
theorem D_pos [Fintype E] (hP : P.Valid Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ}
    (hR : Q.R ≤ Rbar) (hD : Q.D = budget E δ Rbar) : 0 < Q.D := by
  obtain ⟨η, hη0, hη1, hDη, -⟩ := eta_spec hP hδ0 hδ1 hR hD
  rw [hDη]
  exact Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)

/-- `c_max ≥ 0`. -/
theorem cmax_nonneg (hP : P.Valid Q) : 0 ≤ Q.cmax := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hP.m_R_lt
  have q : Fin T := ⟨0, hT⟩
  exact (hP.c_nonneg P.triv q).trans ((hP.c_le_call P.triv q).trans (hP.call_le q))

section counts

variable (hEBS : EBSInequality) (hP : P.Valid Q) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
  (hDη : Q.D = Real.log (1 / η))
include hEBS hP hη0 hη1 hDη

/-- Each one-sided statement in (i) fails for at most `5η T!` orders: the lower agreement bound,
which is also the statement of `𝒢ᵃ`. -/
theorem card_agree_lower {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).aBar e < (P.run Q σ).aHat i e - (P.run Q σ).radA i e)).card : ℝ)
      ≤ 5 * η * T.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (ebs_lower hEBS (P.a e) (lo := 0) (hi := 1) (b := 1) (n := Q.m i) (two_le_T hP)
      (one_le_m hP hi hiR) (m_lt_T hP hiR).le (a_range hP e) hη0 hη1 (by norm_num) hDη)
  rw [run_radA hP hi hiR] at hσ
  exact hσ

/-- The upper agreement bound in (i). -/
theorem card_agree_upper {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).aHat i e + (P.run Q σ).radA i e < (P.run Q σ).aBar e)).card : ℝ)
      ≤ 5 * η * T.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (ebs_upper hEBS (P.a e) (lo := 0) (hi := 1) (b := 1) (n := Q.m i) (two_le_T hP)
      (one_le_m hP hi hiR) (m_lt_T hP hiR).le (a_range hP e) hη0 hη1 (by norm_num) hDη)
  rw [run_radA hP hi hiR] at hσ
  exact hσ

/-- The lower cost bound in (i). -/
theorem card_cost_lower {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).cBar e < (P.run Q σ).cHat i e - (P.run Q σ).radC i e)).card : ℝ)
      ≤ 5 * η * T.factorial :=
  card_le_of_imp (fun σ hσ => hσ)
    (ebs_lower hEBS (P.c e) (lo := 0) (hi := Q.cmax) (b := Q.cmax) (n := Q.m i) (two_le_T hP)
      (one_le_m hP hi hiR) (m_lt_T hP hiR).le (c_range hP e) hη0 hη1 (by ring) hDη)

/-- The upper cost bound in (i). -/
theorem card_cost_upper {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).cHat i e + (P.run Q σ).radC i e < (P.run Q σ).cBar e)).card : ℝ)
      ≤ 5 * η * T.factorial :=
  card_le_of_imp (fun σ hσ => hσ)
    (ebs_upper hEBS (P.c e) (lo := 0) (hi := Q.cmax) (b := Q.cmax) (n := Q.m i) (two_le_T hP)
      (one_le_m hP hi hiR) (m_lt_T hP hiR).le (c_range hP e) hη0 hη1 (by ring) hDη)

/-- The overhead bound in (i). -/
theorem card_over_lower {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).oBar e < (P.run Q σ).oHat i e - (P.run Q σ).radO i e)).card : ℝ)
      ≤ 5 * η * T.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (ebs_lower hEBS (fun q => P.call q - P.c e q) (lo := 0) (hi := Q.cmax) (b := Q.cmax)
      (n := Q.m i) (two_le_T hP) (one_le_m hP hi hiR) (m_lt_T hP hiR).le (o_range hP e)
      hη0 hη1 (by ring) hDη)
  simp only [FiniteModel.oBar, FiniteModel.oHat, FiniteModel.radO, FiniteModel.varO,
    run_o] at hσ
  exact hσ

/-- Each one-sided statement in (ii) fails for at most `5η T!` orders: the lower agreement bound
for the block, by conditioning on the first `m_i` positions. -/
theorem card_block_agree_lower {i j : ℕ} (hij : i < j) (hjR : j ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).aRem i e
          < (P.run Q σ).aBlock i j e - rad Q.D (1 / 4) 1 (Q.m j - Q.m i) (T - Q.m i))).card : ℝ)
      ≤ 5 * η * T.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (block_lower hEBS (P.a e) (lo := 0) (hi := 1) (b := 1) (a_range hP e)
      (m_lt_of_lt hP hij hjR) (m_lt_T hP hjR) hη0 hη1 (by norm_num) hDη)
  rw [show ((1 : ℝ) ^ 2 / 4) = 1 / 4 by norm_num]
  exact hσ

/-- The upper agreement bound for the block in (ii). -/
theorem card_block_agree_upper {i j : ℕ} (hij : i < j) (hjR : j ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).aBlock i j e + rad Q.D (1 / 4) 1 (Q.m j - Q.m i) (T - Q.m i)
          < (P.run Q σ).aRem i e)).card : ℝ)
      ≤ 5 * η * T.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (block_upper hEBS (P.a e) (lo := 0) (hi := 1) (b := 1) (a_range hP e)
      (m_lt_of_lt hP hij hjR) (m_lt_T hP hjR) hη0 hη1 (by norm_num) hDη)
  rw [show ((1 : ℝ) ^ 2 / 4) = 1 / 4 by norm_num]
  exact hσ

/-- The overhead bound for the block in (ii). -/
theorem card_block_over {i j : ℕ} (hij : i < j) (hjR : j ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) =>
        (P.run Q σ).oBlock i j e + rad Q.D (Q.cmax ^ 2 / 4) Q.cmax (Q.m j - Q.m i) (T - Q.m i)
          < (P.run Q σ).oRem i e)).card : ℝ)
      ≤ 5 * η * T.factorial := by
  refine card_le_of_imp (fun σ hσ => ?_)
    (block_upper hEBS (fun q => P.call q - P.c e q) (lo := 0) (hi := Q.cmax) (b := Q.cmax)
      (o_range hP e) (m_lt_of_lt hP hij hjR) (m_lt_T hP hjR) hη0 hη1 (by ring) hDη)
  simp only [FiniteModel.oBlock, FiniteModel.oRem, run_o] at hσ
  exact hσ

open Classical in
/-- Statement (i) consists of five one-sided statements and fails for at most `25η T!` orders. -/
theorem card_not_stmtI {i : ℕ} (hi : 1 ≤ i) (hiR : i ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) => ¬ stmtI (P.run Q σ) i e)).card : ℝ)
      ≤ 25 * η * T.factorial := by
  classical
  have h := card_le_of_imp_or (fun σ (hσ : ¬ stmtI (P.run Q σ) i e) => ?_)
    (card_agree_lower hEBS hP hη0 hη1 hDη hi hiR e)
    (card_le_of_imp_or (fun σ h => h)
      (card_agree_upper hEBS hP hη0 hη1 hDη hi hiR e)
      (card_le_of_imp_or (fun σ h => h)
        (card_cost_lower hEBS hP hη0 hη1 hDη hi hiR e)
        (card_le_of_imp_or (fun σ h => h)
          (card_cost_upper hEBS hP hη0 hη1 hDη hi hiR e)
          (card_over_lower hEBS hP hη0 hη1 hDη hi hiR e))))
  · linarith
  · by_contra hcon
    simp only [not_or, not_lt] at hcon
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcon
    exact hσ ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      by linarith⟩

open Classical in
/-- Statement (ii) consists of three one-sided statements and fails for at most `15η T!` orders. -/
theorem card_not_stmtII {i j : ℕ} (hij : i < j) (hjR : j ≤ Q.R) (e : E) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin T) => ¬ stmtII (P.run Q σ) i j e)).card : ℝ)
      ≤ 15 * η * T.factorial := by
  classical
  have h := card_le_of_imp_or (fun σ (hσ : ¬ stmtII (P.run Q σ) i j e) => ?_)
    (card_block_agree_lower hEBS hP hη0 hη1 hDη hij hjR e)
    (card_le_of_imp_or (fun σ h => h)
      (card_block_agree_upper hEBS hP hη0 hη1 hDη hij hjR e)
      (card_block_over hEBS hP hη0 hη1 hDη hij hjR e))
  · linarith
  · by_contra hcon
    simp only [not_or, not_lt] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    apply hσ
    simp only [stmtII, run_D, run_m, run_T, run_cmax]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

end counts

end FiniteProbAux

open CertifiedEnsembles.FiniteProbAux CertifiedEnsembles.Population.FiniteProbAux

/-- Every run is valid when the population and the parameters are, and `D ≥ 0`. -/
theorem run_valid {P : Population E T} {Q : Params} (hP : P.Valid Q) (hD : 0 ≤ Q.D)
    (σ : Equiv.Perm (Fin T)) : (P.run Q σ).Valid := by
  refine ⟨hP.one_le_R, hP.m_zero, hP.m_lt, hP.m_R_lt, hP.J_sub, hP.α_pos, hP.α_lt_one, hD,
    fun e t ht => ?_, fun t ht => ?_, fun e t ht => ?_, fun e t ht => ?_, fun t ht => ?_⟩ <;>
  simp only [run, seqOf_of_lt _ σ ht]
  · exact hP.a_bin _ _
  · exact hP.a_triv _
  · exact hP.c_nonneg _ _
  · exact hP.c_le_call _ _
  · exact hP.call_le _

/-- The averages over the whole stream do not depend on the order. -/
theorem run_aBar (P : Population E T) (Q : Params) (σ τ : Equiv.Perm (Fin T)) (e : E) :
    (P.run Q σ).aBar e = (P.run Q τ).aBar e ∧ (P.run Q σ).cBar e = (P.run Q τ).cBar e := by
  constructor
  · show avg (seqOf (P.a e) σ) 0 T = avg (seqOf (P.a e) τ) 0 T
    rw [avg_seqOf, avg_seqOf]
  · show avg (seqOf (P.c e) σ) 0 T = avg (seqOf (P.c e) τ) 0 T
    rw [avg_seqOf, avg_seqOf]

/-- **Lemma A.2**, first claim: `Pr(𝒢) ≥ 1 - δ`. -/
theorem lemmaA2_good (hEBS : EBSInequality) {P : Population E T} {Q : Params} (hP : P.Valid Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar)
    (hD : Q.D = budget E δ Rbar) :
    1 - δ ≤ uprob (fun σ => (P.run Q σ).Good) := by
  classical
  obtain ⟨η, hη0, hη1, hDη, hηE⟩ := eta_spec hP hδ0 hδ1 hR hD
  apply one_sub_le_uprob
  have hsplit : ∀ σ, ¬ (P.run Q σ).Good →
      (∃ i ∈ Finset.Icc 1 Q.R, ∃ e ∈ (Finset.univ : Finset E), ¬ stmtI (P.run Q σ) i e) ∨
      (∃ i ∈ Finset.Icc 1 Q.R, ∃ j ∈ Finset.Ioc i Q.R, ∃ e ∈ (Finset.univ : Finset E),
        ¬ stmtII (P.run Q σ) i j e) := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    exact hσ ⟨fun i hi1 hiR e => hcon.1 i (Finset.mem_Icc.mpr ⟨hi1, hiR⟩) e (Finset.mem_univ e),
      fun i j hi1 hij hjR e => by
        have hjR' : j ≤ Q.R := hjR
        exact hcon.2 i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩) j (Finset.mem_Ioc.mpr ⟨hij, hjR'⟩) e
          (Finset.mem_univ e)⟩
  -- the union bound over the `|𝓔|(5R + 3R(R-1)/2)` one-sided statements
  refine (card_le_of_imp_or hsplit
    (card_le_of_imp_exists (Finset.Icc 1 Q.R) (fun σ h => h) (fun i hi =>
      card_le_of_imp_exists Finset.univ (fun σ h => h) (fun e _ =>
        card_not_stmtI hEBS hP hη0 hη1 hDη (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 e)))
    (card_le_of_imp_exists (Finset.Icc 1 Q.R) (fun σ h => h) (fun i hi =>
      card_le_of_imp_exists (Finset.Ioc i Q.R) (fun σ h => h) (fun j hj =>
        card_le_of_imp_exists Finset.univ (fun σ h => h) (fun e _ =>
          card_not_stmtII hEBS hP hη0 hη1 hDη (Finset.mem_Ioc.mp hj).1
            (Finset.mem_Ioc.mp hj).2 e))))).trans ?_
  -- `5η|𝓔|(7R + 3R²)/2 ≤ δ` by the choice of `η` and `R ≤ R̄`
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_Icc, Nat.card_Ioc,
    Nat.add_sub_cancel]
  rw [← Finset.sum_mul]
  have hS := two_mul_sum_Icc_sub Q.R
  have hR1 := hP.one_le_R
  have hSr : (2 : ℝ) * ∑ i ∈ Finset.Icc 1 Q.R, ((Q.R - i : ℕ) : ℝ)
      = (Q.R : ℝ) * ((Q.R : ℝ) - 1) := by
    have h1 : ((2 * ∑ i ∈ Finset.Icc 1 Q.R, (Q.R - i) : ℕ) : ℝ) = ((Q.R * (Q.R - 1) : ℕ) : ℝ) := by
      rw [hS]
    push_cast [Nat.cast_sub hR1] at h1
    exact h1
  set S := ∑ i ∈ Finset.Icc 1 Q.R, ((Q.R - i : ℕ) : ℝ) with hSdef
  have hRR : (Q.R : ℝ) ≤ Rbar := by exact_mod_cast hR
  have hR0 : (0 : ℝ) ≤ Q.R := Nat.cast_nonneg _
  have hW : 7 * (Q.R : ℝ) + 3 * (Q.R : ℝ) ^ 2 ≤ 7 * Rbar + 3 * Rbar ^ 2 := by nlinarith
  have hfac : (0 : ℝ) ≤ T.factorial := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ η * Fintype.card E * T.factorial := by positivity
  calc (Q.R : ℝ) * (Fintype.card E * (25 * η * T.factorial))
        + S * (Fintype.card E * (15 * η * T.factorial))
      = η * Fintype.card E * T.factorial * (5 / 2) * (7 * Q.R + 3 * Q.R ^ 2) := by
        have : S = Q.R * (Q.R - 1) / 2 := by linarith
        rw [this]; ring
    _ ≤ η * Fintype.card E * T.factorial * (5 / 2) * (7 * Rbar + 3 * Rbar ^ 2) := by gcongr
    _ = (5 * η * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2)) * T.factorial / 2 := by ring
    _ = δ * T.factorial := by rw [hηE]; ring

/-- **Lemma A.2**, second claim: `Pr(𝒢ᵃ) ≥ 1 - 2δ/(7 + 3R̄)`. -/
theorem lemmaA2_goodAgree (hEBS : EBSInequality) {P : Population E T} {Q : Params}
    (hP : P.Valid Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar)
    (hD : Q.D = budget E δ Rbar) :
    1 - 2 * δ / (7 + 3 * Rbar) ≤ uprob (fun σ => (P.run Q σ).GoodAgree) := by
  classical
  obtain ⟨η, hη0, hη1, hDη, hηE⟩ := eta_spec hP hδ0 hδ1 hR hD
  apply one_sub_le_uprob
  have hsplit : ∀ σ, ¬ (P.run Q σ).GoodAgree →
      ∃ i ∈ Finset.Icc 1 Q.R, ∃ e ∈ (Finset.univ : Finset E),
        (P.run Q σ).aBar e < (P.run Q σ).aHat i e - (P.run Q σ).radA i e := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    exact hσ (fun i hi1 hiR e => hcon i (Finset.mem_Icc.mpr ⟨hi1, hiR⟩) e (Finset.mem_univ e))
  refine (card_le_of_imp_exists (Finset.Icc 1 Q.R) hsplit (fun i hi =>
    card_le_of_imp_exists Finset.univ (fun σ h => h) (fun e _ =>
      card_agree_lower hEBS hP hη0 hη1 hDη (Finset.mem_Icc.mp hi).1
        (Finset.mem_Icc.mp hi).2 e))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hRR : (Q.R : ℝ) ≤ Rbar := by exact_mod_cast hR
  have hR0 : (0 : ℝ) ≤ Q.R := Nat.cast_nonneg _
  have hfac : (0 : ℝ) ≤ T.factorial := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ 5 * η * Fintype.card E * T.factorial := by positivity
  have h7 : (0 : ℝ) < 7 + 3 * Rbar := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h7]
  calc (Q.R : ℝ) * (Fintype.card E * (5 * η * T.factorial)) * (7 + 3 * Rbar)
      = 5 * η * Fintype.card E * T.factorial * (Q.R * (7 + 3 * Rbar)) := by ring
    _ ≤ 5 * η * Fintype.card E * T.factorial * (Rbar * (7 + 3 * Rbar)) := by gcongr
    _ = (5 * η * Fintype.card E * (7 * Rbar + 3 * Rbar ^ 2)) * T.factorial := by ring
    _ = 2 * δ * T.factorial := by rw [hηE]

/-- **Theorem 1** (agreement): for any checkpoints fixed in advance and any choice of the
incumbents, `A(m_τ, ê) ≥ α` with probability at least `1 - δ`. -/
theorem theorem1 (hEBS : EBSInequality) {P : Population E T} {Q : Params} (hP : P.Valid Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar)
    (hD : Q.D = budget E δ Rbar) (inc : Equiv.Perm (Fin T) → ℕ → E)
    (hinc : ∀ σ, (P.run Q σ).IsIncumbent (inc σ)) :
    1 - δ ≤ uprob (fun σ => Q.α ≤ (P.run Q σ).Agr (inc σ)) := by
  have hD0 := (D_pos hP hδ0 hδ1 hR hD).le
  refine (lemmaA2_good hEBS hP hδ0 hδ1 hR hD).trans (uprob_mono (fun σ hσ => ?_))
  exact FiniteModel.agreement (run_valid hP hD0 σ) hσ.goodAgree (inc σ) (hinc σ)

/-- **Theorem 1 and Remark 1**: for any rule that stops at a checkpoint `1 ≤ τ ≤ R` and deploys an
ensemble certified there, whatever the order of the queries, the agreement target is met with
probability at least `1 - 2δ/(7 + 3R̄)`. -/
theorem theorem1_certified (hEBS : EBSInequality) {P : Population E T} {Q : Params}
    (hP : P.Valid Q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar)
    (hD : Q.D = budget E δ Rbar) (τ : Equiv.Perm (Fin T) → ℕ) (e : Equiv.Perm (Fin T) → E)
    (hτ : ∀ σ, 1 ≤ τ σ ∧ τ σ ≤ Q.R) (he : ∀ σ, (P.run Q σ).certified (τ σ) (e σ)) :
    1 - 2 * δ / (7 + 3 * Rbar) ≤ uprob (fun σ =>
      Q.α ≤ ((Q.m (τ σ) : ℝ) + ∑ t ∈ Finset.Ico (Q.m (τ σ)) T, (P.run Q σ).a (e σ) t) / T) := by
  have hD0 := (D_pos hP hδ0 hδ1 hR hD).le
  refine (lemmaA2_goodAgree hEBS hP hδ0 hδ1 hR hD).trans (uprob_mono (fun σ hσ => ?_))
  exact FiniteModel.agreement_of_certified (run_valid hP hD0 σ) hσ (hτ σ).1 (hτ σ).2 (he σ)

/-- **Theorem 2** (worst-case regret): with the checkpoints of Section 4.3 and `R̄ ≥ R`, for every
minimizer `e†` of `c(e)` over the ensembles with `a(e) ≥ α + Γ`, with probability at least `1 - δ`
the cost of the algorithm exceeds `T c(e†)` by at most `m† c_max + 2T rad(c_max²/4, c_max; m†, T)`,
which is at most the explicit rate of the theorem. -/
theorem theorem2 (hEBS : EBSInequality) {P : Population E T} {Q : Params} (hP : P.Valid Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar)
    (hD : Q.D = budget E δ Rbar) {β lam : ℝ} {m1 : ℕ} (hlam : 0 < lam)
    (hlad : IsLadder Q.R Q.m Q.J β m1 (capOf lam T Q.D))
    (inc : Equiv.Perm (Fin T) → ℕ → E) (hinc : ∀ σ, (P.run Q σ).IsIncumbent (inc σ))
    (σ₀ : Equiv.Perm (Fin T)) (edag : E)
    (hdag : Q.α + (P.run Q σ₀).Gamma (capOf lam T Q.D) ≤ (P.run Q σ₀).aBar edag)
    (hdagmin : ∀ e, Q.α + (P.run Q σ₀).Gamma (capOf lam T Q.D) ≤ (P.run Q σ₀).aBar e →
      (P.run Q σ₀).cBar edag ≤ (P.run Q σ₀).cBar e) :
    1 - δ ≤ uprob (fun σ =>
      (P.run Q σ).Ctot (inc σ) - T * (P.run Q σ).cBar edag
        ≤ capOf lam T Q.D * Q.cmax
          + 2 * T * rad Q.D (Q.cmax ^ 2 / 4) Q.cmax (capOf lam T Q.D) T ∧
      (P.run Q σ).Ctot (inc σ) - T * (P.run Q σ).cBar edag
        ≤ Q.cmax * ((lam + Real.sqrt (2 / lam)) * ((T : ℝ) ^ 2 * Q.D) ^ ((1 : ℝ) / 3)
          + 9 / lam * ((T : ℝ) * Q.D ^ 2) ^ ((1 : ℝ) / 3) + 1)) := by
  have hDpos := D_pos hP hδ0 hδ1 hR hD
  have hcap1 : 1 ≤ capOf lam T Q.D := hlad.one_le_m1.trans hlad.m1_le
  have hcapT : capOf lam T Q.D ≤ T := by
    have h := hlad.basic
    have := hP.m_R_lt
    rw [h.2.2.2.2.1] at this
    exact this.le
  have hrate := thm2_rate hDpos hlam (cmax_nonneg hP) hcap1 hcapT
  refine (lemmaA2_good hEBS hP hδ0 hδ1 hR hD).trans (uprob_mono (fun σ hσ => ?_))
  have hdag' : (P.run Q σ).α + (P.run Q σ).Gamma (capOf lam T Q.D) ≤ (P.run Q σ).aBar edag := by
    rw [(run_aBar P Q σ σ₀ edag).1]
    exact hdag
  have hdagmin' : ∀ e, (P.run Q σ).α + (P.run Q σ).Gamma (capOf lam T Q.D) ≤ (P.run Q σ).aBar e →
      (P.run Q σ).cBar edag ≤ (P.run Q σ).cBar e := by
    intro e he
    rw [(run_aBar P Q σ σ₀ e).1] at he
    rw [(run_aBar P Q σ σ₀ edag).2, (run_aBar P Q σ σ₀ e).2]
    exact hdagmin e he
  have h1 := FiniteModel.thm2_det (run_valid hP hDpos.le σ) hlad hσ (inc σ) (hinc σ) edag
    hdag' hdagmin'
  exact ⟨h1, h1.trans hrate⟩

/-- **Theorem 3** (regret on separated instances): with the checkpoints of Section 4.3,
`m† ≤ T/2` and an instance separated with margin `Δ ∈ (0, 1]` around the cheapest feasible ensemble
`e⋆`, if `m₁ ≤ m_Δ ≤ m†`, then with probability at least `1 - δ` the algorithm stops at or before
the first checkpoint at or beyond `m_Δ`, `m_τ ≤ β m_Δ + 1` and the regret is at most
`c_max (2β m_Δ + 1)`. -/
theorem theorem3 (hEBS : EBSInequality) {P : Population E T} {Q : Params} (hP : P.Valid Q)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {Rbar : ℕ} (hR : Q.R ≤ Rbar)
    (hD : Q.D = budget E δ Rbar) {β lam : ℝ} {m1 : ℕ} (hlam : 0 < lam)
    (hlad : IsLadder Q.R Q.m Q.J β m1 (capOf lam T Q.D)) (hhalf : 2 * capOf lam T Q.D ≤ T)
    (inc : Equiv.Perm (Fin T) → ℕ → E) (hinc : ∀ σ, (P.run Q σ).IsIncumbent (inc σ))
    (σ₀ : Equiv.Perm (Fin T)) (estar : E) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hstar_min : ∀ e, Q.α ≤ (P.run Q σ₀).aBar e → (P.run Q σ₀).cBar estar ≤ (P.run Q σ₀).cBar e)
    (hsep_star : Q.α + Δ ≤ (P.run Q σ₀).aBar estar)
    (hsep : ∀ e, e ≠ estar → (P.run Q σ₀).aBar e ≤ (P.run Q σ₀).alphaRed Q.R - Δ ∨
      (P.run Q σ₀).cBar estar + Δ * Q.cmax ≤ (P.run Q σ₀).cBar e)
    (hm1 : m1 ≤ ⌈2858 * Q.D / Δ ^ 2⌉₊) (hcap : ⌈2858 * Q.D / Δ ^ 2⌉₊ ≤ capOf lam T Q.D) :
    1 - δ ≤ uprob (fun σ =>
      (P.run Q σ).tau (inc σ) ≤ firstAtLeast Q.m Q.R (⌈2858 * Q.D / Δ ^ 2⌉₊ : ℝ) ∧
      ((P.run Q σ).m ((P.run Q σ).tau (inc σ)) : ℝ) ≤ β * ⌈2858 * Q.D / Δ ^ 2⌉₊ + 1 ∧
      (P.run Q σ).Ctot (inc σ) - T * (P.run Q σ).cBar estar
        ≤ Q.cmax * (2 * β * ⌈2858 * Q.D / Δ ^ 2⌉₊ + 1)) := by
  have hD0 := (D_pos hP hδ0 hδ1 hR hD).le
  refine (lemmaA2_good hEBS hP hδ0 hδ1 hR hD).trans (uprob_mono (fun σ hσ => ?_))
  have hab : ∀ e, (P.run Q σ).aBar e = (P.run Q σ₀).aBar e := fun e => (run_aBar P Q σ σ₀ e).1
  have hcb : ∀ e, (P.run Q σ).cBar e = (P.run Q σ₀).cBar e := fun e => (run_aBar P Q σ σ₀ e).2
  have hstar_min' : ∀ e, (P.run Q σ).α ≤ (P.run Q σ).aBar e →
      (P.run Q σ).cBar estar ≤ (P.run Q σ).cBar e := by
    intro e he
    rw [hab] at he
    rw [hcb, hcb]
    exact hstar_min e he
  have hsep_star' : (P.run Q σ).α + Δ ≤ (P.run Q σ).aBar estar := by
    rw [hab]
    exact hsep_star
  have hsep' : ∀ e, e ≠ estar → (P.run Q σ).aBar e ≤ (P.run Q σ).alphaRed (P.run Q σ).R - Δ ∨
      (P.run Q σ).cBar estar + Δ * (P.run Q σ).cmax ≤ (P.run Q σ).cBar e := by
    intro e hne
    rw [hab, hcb, hcb]
    exact hsep e hne
  exact FiniteModel.thm3_det (run_valid hP hD0 σ) hlad hhalf hσ (inc σ) (hinc σ) estar hΔ0 hΔ1
    hstar_min' hsep_star' hsep' hm1 hcap

end Population

end CertifiedEnsembles
