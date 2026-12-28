/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Single-arm Bellman equation, relaxation and priority dynamics (§2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- State 0 is paper state 1. Increasing labels fix the order even for ties. -/
abbrev State (d : ℕ) := Fin d
abbrev V (d : ℕ) := EuclideanSpace ℝ (State d)
abbrev Mat (d : ℕ) := Matrix (State d) (State d) ℝ

variable {d : ℕ}

/-- Real constants in the theorem signatures. -/
def natReal (n : ℕ) : ℝ := n
def ratio (n k : ℕ) : ℝ := natReal n / natReal k
def vec (x : State d → ℝ) : V d := WithLp.toLp (↑(2 : ℕ)) x
def e (i : State d) : V d := EuclideanSpace.single i 1
def dot (x y : V d) : ℝ := ∑ i, x i * y i
def mass (x : V d) : ℝ := ∑ i, x i
def simplex (x : V d) : Prop := (∀ i, 0 ≤ x i) ∧ mass x = 1

/-- false is passive. Each example must establish stochasticity and recurrence. -/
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

/-- Primitivity for each of the 2^d single-arm rules. No population-chain assumption. -/
def Recurrent : Prop := ∀ f, ∃ n : ℕ, 0 < n ∧ ∀ i k, 0 < (D.transition f ^ n) i k

def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h

/-- Equation (2.1), with the bias normalized at paper state 1. -/
def Bellman (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = max (D.charged ν z.2 i false) (D.charged ν z.2 i true)

def optimalAction (ν : ℝ) (i : State d) (a : Bool) : Prop :=
  ∃ z, D.Bellman ν z ∧ z.1 + z.2 i = D.charged ν z.2 i a

def optimalRule (ν : ℝ) (f : Rule d) : Prop :=
  ∃ z, D.Bellman ν z ∧ ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)

/-- Definition 2.1 allows a further active tie after entry into the passive set. -/
def Indexable : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ i,
  D.optimalAction ν i false → D.optimalAction ν' i false

/-- The stronger convention of reference [2] quantifies over every pair of rules. -/
def Nested : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ f f', D.optimalRule ν f →
  D.optimalRule ν' f' → ∀ i, f' i = true → f i = true

def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}
def Standard : Prop := D.Stochastic ∧ D.Recurrent ∧ D.Indexable ∧ Antitone D.index

/-- The normalized pair, subject to BellmanGoal. -/
def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)
def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a

/-- Equation (2.2) permits randomized actions in every state. -/
def feasibleLP (α : ℝ) (z : State d → Bool → ℝ) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧ (∀ k, ∑ a, z k a = ∑ i, ∑ a, z i a * D.P a i k) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = α

def payoffLP (z : State d → Bool → ℝ) : ℝ := ∑ i, ∑ a, z i a * D.r a i
def relaxed (α : ℝ) : ℝ := sSup (D.payoffLP '' {z | D.feasibleLP α z})

def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)

/-- Equation (2.4), the conditional mean, with arbitrary implemented fraction. -/
def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)

def priorityReward (α : ℝ) (m : V d) : ℝ :=
  ∑ i, ((m i - allocation α m i) * D.r false i + allocation α m i * D.r true i)

def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p

/-- Equation (2.5), with one convergence time for the entire simplex. -/
def Uniform (q : ℝ) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖(D.fluid q)^[n] m - p‖ < ε

def Pointwise (q : ℝ) (p : V d) : Prop :=
  ∀ m, simplex m → Tendsto (fun n : ℕ => (D.fluid q)^[n] m) atTop (𝓝 p)

def Stable (q : ℝ) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m, simplex m → ‖m - p‖ < δ →
    ∀ n : ℕ, ‖(D.fluid q)^[n] m - p‖ < ε

def Halving (q : ℝ) (p : V d) : Prop := ∃ h : ℕ, 0 < h ∧
  ∀ m, simplex m → ‖(D.fluid q)^[h] m - p‖ ≤ ‖m - p‖ / natReal 2
end Arm

def Arm.PositiveRational {d : ℕ} (D : Arm d) : Prop :=
  ∀ a i k, 0 < D.P a i k ∧ ∃ r : ℚ, D.P a i k = (r : ℝ)

/-- Singular supplies the fixed point and adjacency equations. -/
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
