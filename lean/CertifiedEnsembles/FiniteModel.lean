import CertifiedEnsembles.Basic

/-!
# The certified lookahead algorithm on a finite stream

This file fixes one realization of the random order: `FiniteModel` holds the scores of every
ensemble at every position of the ordered stream, the checkpoints, the tested checkpoints and the
constants. It defines the estimates of Appendix A.1, certification, the incumbent, the lookahead
sets, the continuation values, the lookahead test and the stopping checkpoint of Algorithm 1, and
the events `𝒢` and `𝒢ᵃ` of Appendix A.1.

Positions are `0, …, T - 1`. At checkpoint `i` the explored queries are the positions
`0, …, m i - 1`, the remaining queries are `m i, …, T - 1` and the block between checkpoints `i < j`
is `m i, …, m j - 1`.

The incumbent is any minimizer of the upper cost bound over the certified ensembles
(`IsIncumbent`); all results hold for every such choice.
-/

open Real Finset

namespace CertifiedEnsembles

/-- One run of the algorithm on a finite stream in a fixed order. `a e t`, `c e t` and `call t` are
the agreement indicator and the cost of ensemble `e` and the full-observation cost at position `t`.
`triv` is the trivial ensemble `0`. -/
structure FiniteModel (E : Type*) where
  T : ℕ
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

namespace FiniteModel

variable {E : Type*} [Fintype E] [DecidableEq E] (M : FiniteModel E)

/-- The standing assumptions: checkpoints `0 = m₀ < m₁ < ⋯ < m_R < T` fixed in advance, tested
checkpoints among the later checkpoints, `α ∈ (0,1)`, `D ≥ 0`, agreement indicators in `{0,1}` with
`a_{0t} = 1`, and `0 ≤ c_{et} ≤ c^all_t ≤ c_max`. -/
structure Valid : Prop where
  one_le_R : 1 ≤ M.R
  m_zero : M.m 0 = 0
  m_lt : ∀ i < M.R, M.m i < M.m (i + 1)
  m_R_lt : M.m M.R < M.T
  J_sub : ∀ i j, j ∈ M.J i → i < j ∧ j ≤ M.R
  α_pos : 0 < M.α
  α_lt_one : M.α < 1
  D_nonneg : 0 ≤ M.D
  a_bin : ∀ e t, t < M.T → M.a e t = 0 ∨ M.a e t = 1
  a_triv : ∀ t, t < M.T → M.a M.triv t = 1
  c_nonneg : ∀ e t, t < M.T → 0 ≤ M.c e t
  c_le_call : ∀ e t, t < M.T → M.c e t ≤ M.call t
  call_le : ∀ t, t < M.T → M.call t ≤ M.cmax

/-- The overhead `o_{et} = c^all_t - c_{et}`. -/
def o (e : E) (t : ℕ) : ℝ := M.call t - M.c e t

/-! ## Averages -/

/-- `a(e)`, `c(e)`, `o(e)`: averages over the whole stream. -/
noncomputable def aBar (e : E) : ℝ := avg (M.a e) 0 M.T
noncomputable def cBar (e : E) : ℝ := avg (M.c e) 0 M.T
noncomputable def oBar (e : E) : ℝ := avg (M.o e) 0 M.T

/-- `â_i(e)`, `ĉ_i(e)`, `ô_i(e)`: averages over the explored queries at checkpoint `i`. -/
noncomputable def aHat (i : ℕ) (e : E) : ℝ := avg (M.a e) 0 (M.m i)
noncomputable def cHat (i : ℕ) (e : E) : ℝ := avg (M.c e) 0 (M.m i)
noncomputable def oHat (i : ℕ) (e : E) : ℝ := avg (M.o e) 0 (M.m i)

/-- `a_{>i}(e)`, `c_{>i}(e)`, `o_{>i}(e)`: averages over the remaining queries. -/
noncomputable def aRem (i : ℕ) (e : E) : ℝ := avg (M.a e) (M.m i) M.T
noncomputable def cRem (i : ℕ) (e : E) : ℝ := avg (M.c e) (M.m i) M.T
noncomputable def oRem (i : ℕ) (e : E) : ℝ := avg (M.o e) (M.m i) M.T

/-- `a_{i:j}(e)`, `o_{i:j}(e)`: averages over the block between checkpoints `i` and `j`. -/
noncomputable def aBlock (i j : ℕ) (e : E) : ℝ := avg (M.a e) (M.m i) (M.m j)
noncomputable def oBlock (i j : ℕ) (e : E) : ℝ := avg (M.o e) (M.m i) (M.m j)

/-- Sample variances over the explored queries: `â(1-â)` for the agreement (as in the paper) and the
biased sample variance for the cost and the overhead. -/
noncomputable def varA (i : ℕ) (e : E) : ℝ := M.aHat i e * (1 - M.aHat i e)
noncomputable def varC (i : ℕ) (e : E) : ℝ := svar (M.c e) 0 (M.m i)
noncomputable def varO (i : ℕ) (e : E) : ℝ := svar (M.o e) 0 (M.m i)

/-! ## Estimates for the deployment decision -/

/-- The factor `T/(T - m_i)`. -/
noncomputable def scale (i : ℕ) : ℝ := (M.T : ℝ) / ((M.T : ℝ) - M.m i)

noncomputable def radA (i : ℕ) (e : E) : ℝ := rad M.D (M.varA i e) 1 (M.m i) M.T
noncomputable def radC (i : ℕ) (e : E) : ℝ := rad M.D (M.varC i e) M.cmax (M.m i) M.T
noncomputable def radO (i : ℕ) (e : E) : ℝ := rad M.D (M.varO i e) M.cmax (M.m i) M.T

/-- The lower bound `a̲_i(e)` of (10), with the convention `a̲_i(0) = 1`. -/
noncomputable def aLow (i : ℕ) (e : E) : ℝ :=
  if e = M.triv then 1 else max (M.aHat i e - M.scale i * M.radA i e) 0

/-- The upper bound `c̄_i(e)`, capped at `c_max`. -/
noncomputable def cUp (i : ℕ) (e : E) : ℝ := min (M.cHat i e + M.scale i * M.radC i e) M.cmax

/-- The lower bound `c̲_i(e)`. -/
noncomputable def cLow (i : ℕ) (e : E) : ℝ := max (M.cHat i e - M.scale i * M.radC i e) 0

/-- The reduced target `α_i` of (3). -/
noncomputable def alphaRed (i : ℕ) : ℝ := max ((M.α * M.T - M.m i) / ((M.T : ℝ) - M.m i)) 0

/-- Ensemble `e` is certified at checkpoint `i`. -/
def certified (i : ℕ) (e : E) : Prop := M.alphaRed i ≤ M.aLow i e

/-! ## Lookahead sets and continuation values -/

/-- The radius `r^a_{i,j}(e)` of the plausible change (A.2). -/
noncomputable def rA (i j : ℕ) (e : E) : ℝ :=
  ((M.m j : ℝ) - M.m i) / M.m j *
    (M.scale i * M.radA i e + rad M.D (1 / 4) 1 (M.m j - M.m i) (M.T - M.m i))

/-- Left endpoint of the lookahead interval `𝓘_{i,j}(e) = 𝓠_{i,j}(e) ∩ [[â - r]₊, min{â + r, 1}]`,
with `𝓘_{i,j}(0) = {1}`. -/
noncomputable def Ilo (i j : ℕ) (e : E) : ℝ :=
  if e = M.triv then 1 else
    max ((M.m i : ℝ) * M.aHat i e / M.m j) (max (M.aHat i e - M.rA i j e) 0)

/-- Right endpoint of the lookahead interval. -/
noncomputable def Ihi (i j : ℕ) (e : E) : ℝ :=
  if e = M.triv then 1 else
    min (((M.m i : ℝ) * M.aHat i e + ((M.m j : ℝ) - M.m i)) / M.m j)
      (min (M.aHat i e + M.rA i j e) 1)

/-- The lower confidence bound `a̲_j(q)` for a hypothetical average agreement `q` at checkpoint `j`. -/
noncomputable def aLowQ (j : ℕ) (q : ℝ) : ℝ :=
  max (q - M.scale j * rad M.D (q * (1 - q)) 1 (M.m j) M.T) 0

/-- Membership in the lookahead set `𝓛_{i,j}` of (A.3). -/
def inL (i j : ℕ) (e : E) : Prop :=
  e = M.triv ∨
    (M.Ilo i j e ≤ M.Ihi i j e ∧
      M.alphaRed j ≤ sSup (M.aLowQ j '' Set.Icc (M.Ilo i j e) (M.Ihi i j e)))

/-- The radius `r^o_{i,j}(e)`. -/
noncomputable def rO (i j : ℕ) (e : E) : ℝ :=
  M.scale i * M.radO i e + rad M.D (M.cmax ^ 2 / 4) M.cmax (M.m j - M.m i) (M.T - M.m i)

/-- The lower bound `o̲_{i:j}(e)` on the average overhead over the block. -/
noncomputable def oLowBlock (i j : ℕ) (e : E) : ℝ := max (M.oHat i e - M.rO i j e) 0

/-- The value of a switch to `e` in the continuation value (A.4). -/
noncomputable def contVal (i j : ℕ) (e : E) : ℝ :=
  ((M.T : ℝ) - M.m i) * M.cLow i e + ((M.m j : ℝ) - M.m i) * M.oLowBlock i j e

/-- The realized cost `C_{i→j}(e)` of continuing the exploration to checkpoint `j` and then
deploying `e`. -/
noncomputable def Ccont (i j : ℕ) (e : E) : ℝ :=
  ∑ t ∈ Finset.Ico (M.m i) (M.m j), M.call t + ∑ t ∈ Finset.Ico (M.m j) M.T, M.c e t

/-! ## The incumbent, the lookahead test and the stopping checkpoint -/

/-- `inc i` is an incumbent (4) at every checkpoint `1 ≤ i ≤ R`. -/
def IsIncumbent (inc : ℕ → E) : Prop :=
  ∀ i, 1 ≤ i → i ≤ M.R →
    M.certified i (inc i) ∧ ∀ e, M.certified i e → M.cUp i (inc i) ≤ M.cUp i e

/-- The stop value `Stop_i = (T - m_i) c̄_i(ê_i)`. -/
noncomputable def stopVal (inc : ℕ → E) (i : ℕ) : ℝ := ((M.T : ℝ) - M.m i) * M.cUp i (inc i)

open Classical in
/-- The continuation value `Cont_{i→j}` of (A.4), `+∞` (`⊤`) if no ensemble qualifies. -/
noncomputable def Cont (inc : ℕ → E) (i j : ℕ) : WithTop ℝ :=
  (Finset.univ.filter (fun e => M.inL i j e ∧ e ≠ inc i)).inf
    (fun e => ((M.contVal i j e : ℝ) : WithTop ℝ))

/-- The lookahead test (5): `Stop_i ≤ min_{j ∈ 𝓙_i} Cont_{i→j}`. -/
def stopRule (inc : ℕ → E) (i : ℕ) : Prop :=
  ∀ j ∈ M.J i, ((M.stopVal inc i : ℝ) : WithTop ℝ) ≤ M.Cont inc i j

open Classical in
/-- The stopping checkpoint `τ` of Algorithm 1: the first checkpoint `i ≥ 1` with `𝓙_i = ∅` or at
which the lookahead test holds. -/
noncomputable def tau (inc : ℕ → E) : ℕ :=
  if h : ∃ i, 1 ≤ i ∧ i ≤ M.R ∧ (M.J i = ∅ ∨ M.stopRule inc i) then Nat.find h else M.R

/-- The deployed ensemble `ê = ê_τ`. -/
noncomputable def ehat (inc : ℕ → E) : E := inc (M.tau inc)

/-- The total cost `C_tot(m_τ, ê)` of (1). -/
noncomputable def Ctot (inc : ℕ → E) : ℝ :=
  ∑ t ∈ Finset.range (M.m (M.tau inc)), M.call t
    + ∑ t ∈ Finset.Ico (M.m (M.tau inc)) M.T, M.c (M.ehat inc) t

/-- The agreement `A(m_τ, ê)` of (1). -/
noncomputable def Agr (inc : ℕ → E) : ℝ :=
  ((M.m (M.tau inc) : ℝ) + ∑ t ∈ Finset.Ico (M.m (M.tau inc)) M.T, M.a (M.ehat inc) t) / M.T

/-! ## The events `𝒢` and `𝒢ᵃ` of Appendix A.1 -/

/-- The event `𝒢`: statement (i) at every checkpoint `1 ≤ i ≤ R` and statement (ii) for every
pair of checkpoints `1 ≤ i < j ≤ R`, for every ensemble. -/
def Good : Prop :=
  (∀ i, 1 ≤ i → i ≤ M.R → ∀ e,
      |M.aHat i e - M.aBar e| ≤ M.radA i e ∧
      |M.cHat i e - M.cBar e| ≤ M.radC i e ∧
      M.oHat i e ≤ M.oBar e + M.radO i e) ∧
  (∀ i j, 1 ≤ i → i < j → j ≤ M.R → ∀ e,
      |M.aBlock i j e - M.aRem i e| ≤ rad M.D (1 / 4) 1 (M.m j - M.m i) (M.T - M.m i) ∧
      M.oRem i e - rad M.D (M.cmax ^ 2 / 4) M.cmax (M.m j - M.m i) (M.T - M.m i)
        ≤ M.oBlock i j e)

/-- The event `𝒢ᵃ ⊇ 𝒢`: the lower half of the agreement statement in (i). -/
def GoodAgree : Prop :=
  ∀ i, 1 ≤ i → i ≤ M.R → ∀ e, M.aHat i e - M.radA i e ≤ M.aBar e

end FiniteModel

end CertifiedEnsembles
