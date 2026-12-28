/- Canonical comparison for frozen supporting propositions of the Whittle paper. See NOTICE and obligations.tsv. -/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import Mathlib.Analysis.Convex.Function

public import Mathlib.Analysis.Calculus.ContDiff.Defs

public import Mathlib.Probability.Distributions.Binomial

public import Mathlib.Tactic.NormNum

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option maxRecDepth 4096

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev State (d : ℕ) := Fin d

abbrev V (d : ℕ) := EuclideanSpace ℝ (State d)

abbrev Mat (d : ℕ) := Matrix (State d) (State d) ℝ

variable {d : ℕ}

def natReal (n : ℕ) : ℝ := n

def vec (x : State d → ℝ) : V d := WithLp.toLp (↑(2 : ℕ)) x

def e (i : State d) : V d := EuclideanSpace.single i 1

def dot (x y : V d) : ℝ := ∑ i, x i * y i

def mass (x : V d) : ℝ := ∑ i, x i

def simplex (x : V d) : Prop := (∀ i, 0 ≤ x i) ∧ mass x = 1

structure Arm (d : ℕ) where
  P : Bool → Mat d
  r : Bool → State d → ℝ

abbrev Rule (d : ℕ) := State d → Bool

def bit (a : Bool) : ℝ := if a then 1 else 0

namespace Arm

variable (D : Arm d)

def row (i : State d) (a : Bool) : V d := vec (D.P a i)

def transition (f : Rule d) : Mat d := Matrix.of fun i k => D.P (f i) i k

def Stochastic : Prop := 0 < d ∧ ∀ i a, simplex (D.row i a)

def Recurrent : Prop := ∀ f, ∃ n : ℕ, 0 < n ∧ ∀ i k, 0 < (D.transition f ^ n) i k

def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h

def Bellman (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = max (D.charged ν z.2 i false) (D.charged ν z.2 i true)

def optimalAction (ν : ℝ) (i : State d) (a : Bool) : Prop :=
  ∃ z, D.Bellman ν z ∧ z.1 + z.2 i = D.charged ν z.2 i a

def Indexable : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ i,
  D.optimalAction ν i false → D.optimalAction ν' i false

def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}

def Standard : Prop := D.Stochastic ∧ D.Recurrent ∧ D.Indexable ∧ Antitone D.index

def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)

def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a

def feasibleLP (α : ℝ) (z : State d → Bool → ℝ) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧ (∀ k, ∑ a, z k a = ∑ i, ∑ a, z i a * D.P a i k) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = α

def payoffLP (z : State d → Bool → ℝ) : ℝ := ∑ i, ∑ a, z i a * D.r a i

def relaxed (α : ℝ) : ℝ := sSup (D.payoffLP '' {z | D.feasibleLP α z})

def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)

def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)

def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p

def Uniform (q : ℝ) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖(D.fluid q)^[n] m - p‖ < ε

end Arm

structure Cut (d : ℕ) where
  q : ℝ
  p : V d
  j : State d
  ell : State d

def atCut (q : ℝ) (p : V d) (j : State d) : Prop := (∑ i ∈ Finset.Iic j, p i) = q

def Regular (q : ℝ) (p : V d) : Prop := ¬ ∃ j, atCut q p j

namespace Cut

variable (C : Cut d) (D : Arm d)

def Singular : Prop :=
  D.Fixed C.q C.p ∧ C.ell.val = C.j.val + 1 ∧ atCut C.q C.p C.j

def prices : Set ℝ := Set.Icc (D.index C.ell) (D.index C.j)

def high (i : State d) : Bool := decide (i ≤ C.j)

def H : V d := vec fun i => bit (C.high i)

def s : V d := vec fun i => 1 - natReal 2 * C.H i

def cost (ν : ℝ) : V d := vec fun i => D.slack ν i (!C.high i)

def Strict (ν : ℝ) : Prop :=
  ν ∈ Set.Ioo (D.index C.ell) (D.index C.j) ∧ ∀ i, 0 < C.cost D ν i

def k (ν β : ℝ) : ℝ :=
  (ν - D.index C.ell) * max β 0 + (D.index C.j - ν) * max (-β) 0

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

structure Budget where
  N : ℕ
  K : ℕ
  pos : 0 < K
  lt : K < N

namespace Budget

variable (b : Budget)

def alpha : ℝ := (b.K : ℝ) / b.N

def t : ℝ := (Real.sqrt b.N)⁻¹

def beta (q : ℝ) : ℝ := ((b.K : ℝ) - b.N * q) / Real.sqrt b.N

end Budget

variable {d : ℕ} {b : Budget}

namespace Arm

variable (D : Arm d)

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev Counts (d : ℕ) := State d → ℕ

variable {d : ℕ} {b : Budget}

def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N

def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N

def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

def byRank (b : Budget) (rank : State d → ℕ) (m : Counts d) : Counts d :=
  fun i => min (m i) (b.K - ∑ k ∈ Finset.univ.filter (fun k => rank k < rank i), m k)

def wCounts (b : Budget) (m : Counts d) : Counts d := byRank b Fin.val m

def groupSize (m l : Counts d) (i : State d) (a : Bool) : ℕ :=
  if a then l i else m i - l i

abbrev Draws (m l : Counts d) :=
  (i : State d) → (a : Bool) → Fin (groupSize m l i a) → State d

def destinations {m l : Counts d} (y : Draws m l) : Counts d := fun k =>
  ∑ i, ∑ a, (Finset.univ.filter (fun r => y i a r = k)).card

namespace Arm

variable (D : Arm d)

def drawWeight {m l : Counts d} (y : Draws m l) : ℝ :=
  ∏ i, ∏ a, ∏ r, D.P a i (y i a r)

def countStep (m l m' : Counts d) : ℝ :=
  ∑ y : Draws m l, if destinations y = m' then D.drawWeight y else 0

def StationaryOccupation (b : Budget) (law : PMF (Counts d × Counts d)) : Prop :=
  (∀ z ∈ law.support, Feasible b z.1 z.2) ∧
  ∀ m', ∑' l, (law (m',l)).toReal =
    ∑' z, (law z).toReal * D.countStep z.1 z.2 m'

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} {b : Budget}

def countReward (D : Arm d) (b : Budget) (m l : Counts d) : ℝ :=
  (∑ i, ∑ a, (groupSize m l i a : ℝ) * D.r a i) / b.N

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

namespace Cut

variable (C : Cut d) (D : Arm d)

def A : V d →ₗ[ℝ] V d := linear (D.transition C.high).transpose

def change (i : State d) : V d := D.row i (!C.high i) - D.row i (C.high i)

def B : V d →ₗ[ℝ] V d := linear (Matrix.of fun i k => C.change D k i)

def drift (x u : V d) : V d := C.A D x + C.B D u

def actions (β : ℝ) (x : V d) : Set (V d) :=
  {u | (∀ i, 0 ≤ u i) ∧ dot C.s u = β - dot C.H x}

def w (β : ℝ) (x : V d) : V d :=
  max (dot C.H x - β) 0 • e C.j + max (β - dot C.H x) 0 • e C.ell

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

abbrev Occupation (d : ℕ) := State d → Bool → ℝ

variable {d : ℕ} {b : Budget}

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ}

def priorityMass (α : ℝ) (m : V d) : Occupation d := fun i a =>
  if a then Arm.allocation α m i else m i - Arm.allocation α m i

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

namespace Cut

variable (C : Cut d)

def X (b : Budget) (m : Counts d) : V d := b.t⁻¹ • (proportions b m - C.p)

def changes (m l : Counts d) : Counts d :=
  fun i => if C.high i then m i - l i else l i

def U (b : Budget) (m l : Counts d) : V d :=
  vec fun i => b.t * C.changes m l i

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def resolvent (x : V d) : V d := ∑' n : ℕ, (C.A D ^ n) x

def psi (x : V d) : ℝ := dot C.H (resolvent C D x)

def gamma : V d := vec fun i => C.s i + psi C D (C.change D i)

def slope (i : State d) : ℝ := C.s i * gamma C D i

def BothPositive : Prop := 0 < slope C D C.j ∧ 0 < slope C D C.ell

def StableMatrixGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  C.A D C.p = C.p ∧ dot C.H C.p = C.q ∧
  (∀ i, C.change D i ∈ tangent d) ∧ (∀ u, C.B D u ∈ tangent d) ∧
  (∃ L r : ℝ, 0 < L ∧ 0 < r ∧ r < 1 ∧ ∀ x ∈ tangent d, ∀ n : ℕ,
    ‖(C.A D ^ n) x‖ ≤ L * r^n * ‖x‖) ∧
  ∀ x ∈ tangent d, C.A D x ∈ tangent d ∧ Summable (fun n : ℕ => (C.A D ^ n) x) ∧
    ∀ z, z = resolvent C D x ↔ z ∈ tangent d ∧ z - C.A D z = x

def Evaluates (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = D.charged ν z.2 i (C.high i)

def extendedCost (ν : ℝ) (z : ℝ × V d) (i : State d) : ℝ :=
  z.1 + z.2 i - D.charged ν z.2 i (!C.high i)

def PriceGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  (∀ ν, ∃! z, Evaluates C D ν z) ∧
  (∀ ν ξ z z', Evaluates C D ν z → Evaluates C D ξ z' →
    ∀ i, extendedCost C D ξ z' i - extendedCost C D ν z i = (ξ-ν) * gamma C D i) ∧
  (∀ ν ∈ C.prices D, Evaluates C D ν (D.gh ν) ∧
    C.cost D ν C.j = slope C D C.j * (D.index C.j - ν) ∧
    C.cost D ν C.ell = slope C D C.ell * (ν - D.index C.ell)) ∧
  ((D.Uniform C.q C.p ∨ ∃ ν, C.Strict D ν) → BothPositive C D) ∧
  ∀ β x, x ∈ tangent d → ∀ u ∈ C.actions β x,
    dot (gamma C D) u = β + psi C D (C.drift D x u - x)

def QuotaShiftGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  BothPositive C D → ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < |δ| → |δ| < r →
    let i := if 0 < δ then C.ell else C.j
    let a := |δ| / slope C D i
    let p := C.p + a • resolvent C D (C.change D i)
    D.Fixed (C.q + δ) p ∧ Regular (C.q + δ) p ∧
      priorityMass (C.q + δ) p i (!C.high i) = a ∧
      (∀ j, j ≠ i → priorityMass (C.q + δ) p j (!C.high j) = 0) ∧
      D.relaxed (C.q + δ) = D.relaxed C.q + D.index i * δ

def IntegerActionsGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → ∀ (b : Budget) (m : Counts d), ValidCounts b m →
    C.X b m ∈ tangent d ∧
    (∀ l l', Feasible b m l → Feasible b m l' → C.U b m l = C.U b m l' → l = l') ∧
    ∀ u : V d, (∃ l, Feasible b m l ∧ u = C.U b m l) ↔
        u ∈ C.actions (b.beta C.q) (C.X b m) ∧
        ∀ i, b.t * u i ≤ proportions b m i ∧ ∃ k : ℕ, u i / b.t = (k : ℝ)

def LocalPriorityGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → (∀ β x, C.w β x ∈ C.actions β x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ (b : Budget) m, ValidCounts b m →
      |b.alpha - C.q| + ‖proportions b m - C.p‖ < r →
        C.U b m (wCounts b m) = C.w (b.beta C.q) (C.X b m)

def OccupationSlackGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → BothPositive C D → ∃ r : ℝ, 0 < r ∧ ∀ ν ∈ C.prices D, ∀ b : Budget,
    |b.alpha - C.q| < r →
    (∀ law, D.StationaryOccupation b law →
      (D.relaxed b.alpha - ∫ z, countReward D b z.1 z.2 ∂law.toMeasure) / b.t =
        (∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂law.toMeasure) - C.k D ν (b.beta C.q)) ∧
    ∀ z, D.feasibleLP b.alpha z →
      (D.relaxed b.alpha - D.payoffLP z) / b.t =
        (∑ i, C.cost D ν i * z i (!C.high i)) / b.t - C.k D ν (b.beta C.q)

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

inductive Branch where
  | priority
  | optimum

namespace Cut

variable {d : ℕ} (C : Cut d) (D : Arm d)

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Support.Lattice

variable {d k : ℕ} (C : Cut d) (D : Arm d)

structure Roots (d k : ℕ) where
  root : State d → State d
  vertex : State k → State d

namespace Roots

variable (R : Roots d k)

end Roots

end Support.Lattice

end Whittle

namespace Whittle.Proofs

theorem supportCutAnalysis : Whittle.Support.StableMatrixGoal ∧
  Whittle.Support.PriceGoal ∧
  Whittle.Support.QuotaShiftGoal ∧
  Whittle.Support.IntegerActionsGoal ∧
  Whittle.Support.LocalPriorityGoal ∧
  Whittle.Support.OccupationSlackGoal := by
  sorry

end Whittle.Proofs
