import CertifiedEnsembles.Ladder

/-!
# The certified lookahead algorithm on the discounted stream (Appendix B)

This file fixes one realization of the infinite stream: `DiscModel` holds the scores of every
ensemble at every position, the means `a(e)`, `c(e)`, `o(e)` of the law of the queries, the
checkpoints and the constants. It defines the estimates of Appendix B.1 (with `rad_H` in place of
`rad`, the factor `1` in place of `T/(T - m_i)` and the target `α` at every checkpoint), the
algorithm, the cost `J_γ` and the event `𝒢_H` of Lemma B.3.

Positions are `0, 1, 2, …`; the paper's query `t` is position `t - 1` and carries the weight
`γ^{t-1}`, so that position `t` carries the weight `γ^t`.
-/

open Real Finset

namespace CertifiedEnsembles

/-- The radius `rad_H(σ², b; m) = √(2σ²D/m) + 3bD/m` of (B.1). -/
noncomputable def radH (D σsq b : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (2 * σsq * D / m) + 3 * b * D / m

/-- One realization of the discounted stream. `a e t`, `c e t` and `call t` are the scores at
position `t`, and `aμ e`, `cμ e`, `oμ e` are the means `a(e)`, `c(e)`, `o(e)` of the law. -/
structure DiscModel (E : Type*) where
  γ : ℝ
  R : ℕ
  m : ℕ → ℕ
  J : ℕ → Finset ℕ
  α : ℝ
  D : ℝ
  cmax : ℝ
  triv : E
  a : E → ℕ → ℝ
  c : E → ℕ → ℝ
  call : ℕ → ℝ
  aμ : E → ℝ
  cμ : E → ℝ
  oμ : E → ℝ

namespace DiscModel

variable {E : Type*} [Fintype E] [DecidableEq E] (M : DiscModel E)

/-- The effective horizon `H = 1/(1 - γ)`. -/
noncomputable def H : ℝ := 1 / (1 - M.γ)

/-- The standing assumptions. -/
structure Valid : Prop where
  γ_pos : 0 < M.γ
  γ_lt_one : M.γ < 1
  one_le_R : 1 ≤ M.R
  m_zero : M.m 0 = 0
  m_lt : ∀ i < M.R, M.m i < M.m (i + 1)
  J_sub : ∀ i j, j ∈ M.J i → i < j ∧ j ≤ M.R
  α_pos : 0 < M.α
  α_lt_one : M.α < 1
  D_nonneg : 0 ≤ M.D
  cmax_nonneg : 0 ≤ M.cmax
  a_bin : ∀ e t, M.a e t = 0 ∨ M.a e t = 1
  a_triv : ∀ t, M.a M.triv t = 1
  c_nonneg : ∀ e t, 0 ≤ M.c e t
  c_le_call : ∀ e t, M.c e t ≤ M.call t
  call_le : ∀ t, M.call t ≤ M.cmax
  aμ_mem : ∀ e, 0 ≤ M.aμ e ∧ M.aμ e ≤ 1
  aμ_triv : M.aμ M.triv = 1
  cμ_mem : ∀ e, 0 ≤ M.cμ e ∧ M.cμ e ≤ M.cmax
  oμ_mem : ∀ e, 0 ≤ M.oμ e ∧ M.oμ e ≤ M.cmax

/-- The overhead `o_{et} = c^all_t - c_{et}`. -/
def o (e : E) (t : ℕ) : ℝ := M.call t - M.c e t

/-! ## Estimates -/

noncomputable def aHat (i : ℕ) (e : E) : ℝ := avg (M.a e) 0 (M.m i)
noncomputable def cHat (i : ℕ) (e : E) : ℝ := avg (M.c e) 0 (M.m i)
noncomputable def oHat (i : ℕ) (e : E) : ℝ := avg (M.o e) 0 (M.m i)
/-- The average agreement `a_{i:j}(e)` over the block between checkpoints `i` and `j`. -/
noncomputable def aBlock (i j : ℕ) (e : E) : ℝ := avg (M.a e) (M.m i) (M.m j)

noncomputable def varA (i : ℕ) (e : E) : ℝ := M.aHat i e * (1 - M.aHat i e)
noncomputable def varC (i : ℕ) (e : E) : ℝ := svar (M.c e) 0 (M.m i)
noncomputable def varO (i : ℕ) (e : E) : ℝ := svar (M.o e) 0 (M.m i)

noncomputable def radA (i : ℕ) (e : E) : ℝ := radH M.D (M.varA i e) 1 (M.m i)
noncomputable def radC (i : ℕ) (e : E) : ℝ := radH M.D (M.varC i e) M.cmax (M.m i)
noncomputable def radO (i : ℕ) (e : E) : ℝ := radH M.D (M.varO i e) M.cmax (M.m i)

/-- `a̲_i(e)`, with `a̲_i(0) = 1`. -/
noncomputable def aLow (i : ℕ) (e : E) : ℝ :=
  if e = M.triv then 1 else max (M.aHat i e - M.radA i e) 0
noncomputable def cUp (i : ℕ) (e : E) : ℝ := min (M.cHat i e + M.radC i e) M.cmax
noncomputable def cLow (i : ℕ) (e : E) : ℝ := max (M.cHat i e - M.radC i e) 0
noncomputable def oLow (i : ℕ) (e : E) : ℝ := max (M.oHat i e - M.radO i e) 0

/-- Ensemble `e` is certified at checkpoint `i`: `a̲_i(e) ≥ α`. -/
def certified (i : ℕ) (e : E) : Prop := M.α ≤ M.aLow i e

/-- The radius `r^a_{i,j}(e)` of the plausible change. -/
noncomputable def rA (i j : ℕ) (e : E) : ℝ :=
  ((M.m j : ℝ) - M.m i) / M.m j * (M.radA i e + radH M.D (1 / 4) 1 (M.m j - M.m i))

/-- The lookahead interval `𝓘_{i,j}(e)`, with `𝓘_{i,j}(0) = {1}`. -/
noncomputable def Ilo (i j : ℕ) (e : E) : ℝ :=
  if e = M.triv then 1 else
    max ((M.m i : ℝ) * M.aHat i e / M.m j) (max (M.aHat i e - M.rA i j e) 0)
noncomputable def Ihi (i j : ℕ) (e : E) : ℝ :=
  if e = M.triv then 1 else
    min (((M.m i : ℝ) * M.aHat i e + ((M.m j : ℝ) - M.m i)) / M.m j)
      (min (M.aHat i e + M.rA i j e) 1)

/-- `a̲_j(q) = [q - rad_H(q(1-q), 1; m_j)]₊`. -/
noncomputable def aLowQ (j : ℕ) (q : ℝ) : ℝ := max (q - radH M.D (q * (1 - q)) 1 (M.m j)) 0

/-- Membership in the lookahead set `𝓛_{i,j}`. -/
def inL (i j : ℕ) (e : E) : Prop :=
  e = M.triv ∨
    (M.Ilo i j e ≤ M.Ihi i j e ∧
      M.α ≤ sSup (M.aLowQ j '' Set.Icc (M.Ilo i j e) (M.Ihi i j e)))

/-- The weight `G_{m,m'} = γ^m (1 - γ^{m'-m}) H` of the queries at the positions `m, …, m' - 1`. -/
noncomputable def G (mm mm' : ℕ) : ℝ := M.γ ^ mm * (1 - M.γ ^ (mm' - mm)) * M.H

/-- The value of a switch to `e` in the continuation value. -/
noncomputable def contVal (i j : ℕ) (e : E) : ℝ :=
  M.γ ^ M.m i * M.H * M.cLow i e + M.G (M.m i) (M.m j) * M.oLow i e

/-- The expected discounted cost `C_{i→j}(e) = γ^{m_i} H c(e) + G_{m_i,m_j} o(e)` of continuing to
checkpoint `j` and then deploying `e`, in the part that depends on this decision. -/
noncomputable def Ccont (i j : ℕ) (e : E) : ℝ :=
  M.γ ^ M.m i * M.H * M.cμ e + M.G (M.m i) (M.m j) * M.oμ e

/-! ## The algorithm -/

def IsIncumbent (inc : ℕ → E) : Prop :=
  ∀ i, 1 ≤ i → i ≤ M.R →
    M.certified i (inc i) ∧ ∀ e, M.certified i e → M.cUp i (inc i) ≤ M.cUp i e

/-- `Stop_i = γ^{m_i} H c̄_i(ê_i)`. -/
noncomputable def stopVal (inc : ℕ → E) (i : ℕ) : ℝ := M.γ ^ M.m i * M.H * M.cUp i (inc i)

open Classical in
noncomputable def Cont (inc : ℕ → E) (i j : ℕ) : WithTop ℝ :=
  (Finset.univ.filter (fun e => M.inL i j e ∧ e ≠ inc i)).inf
    (fun e => ((M.contVal i j e : ℝ) : WithTop ℝ))

def stopRule (inc : ℕ → E) (i : ℕ) : Prop :=
  ∀ j ∈ M.J i, ((M.stopVal inc i : ℝ) : WithTop ℝ) ≤ M.Cont inc i j

open Classical in
noncomputable def tau (inc : ℕ → E) : ℕ :=
  if h : ∃ i, 1 ≤ i ∧ i ≤ M.R ∧ (M.J i = ∅ ∨ M.stopRule inc i) then Nat.find h else M.R

noncomputable def ehat (inc : ℕ → E) : E := inc (M.tau inc)

/-- The cost `J_γ(m, e) = Σ_{t < m} γ^t c^all_t + γ^m H c(e)`. -/
noncomputable def Jgam (mm : ℕ) (e : E) : ℝ :=
  ∑ t ∈ Finset.range mm, M.γ ^ t * M.call t + M.γ ^ mm * M.H * M.cμ e

/-- The cost `J_γ(m_τ, ê)` of the algorithm. -/
noncomputable def Jalg (inc : ℕ → E) : ℝ := M.Jgam (M.m (M.tau inc)) (M.ehat inc)

/-- The expected discounted agreement `1 - γ^{m_τ} + γ^{m_τ} a(ê)` of the algorithm, given the
information at the time of commitment. -/
noncomputable def expAgr (inc : ℕ → E) : ℝ :=
  1 - M.γ ^ M.m (M.tau inc) + M.γ ^ M.m (M.tau inc) * M.aμ (M.ehat inc)

/-! ## The event `𝒢_H` of Lemma B.3 -/

def Good : Prop :=
  (∀ i, 1 ≤ i → i ≤ M.R → ∀ e,
      |M.aHat i e - M.aμ e| ≤ M.radA i e ∧
      |M.cHat i e - M.cμ e| ≤ M.radC i e ∧
      |M.oHat i e - M.oμ e| ≤ M.radO i e) ∧
  (∀ i j, 1 ≤ i → i < j → j ≤ M.R → ∀ e,
      |M.aBlock i j e - M.aμ e| ≤ radH M.D (1 / 4) 1 (M.m j - M.m i))

/-- The event `𝒢_H^a ⊇ 𝒢_H`: the agreement statements at all checkpoints. -/
def GoodAgree : Prop :=
  ∀ i, 1 ≤ i → i ≤ M.R → ∀ e, |M.aHat i e - M.aμ e| ≤ M.radA i e

end DiscModel

end CertifiedEnsembles
