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

/-! # Supporting proposition • first-order comparison and Proposition 6.1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

/- Whittle.Arm -/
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

/- Whittle.Population -/
namespace Whittle

/-- An integer quota strictly between zero and the population size. -/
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

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d
abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}
abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)
abbrev Initial (d : ℕ) (b : Budget) := PMF (Pop d b)

/-- A randomized choice among K-subsets, given every past state and move
(newest first) and the current labeled population. -/
abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)

variable {d : ℕ} {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

/-- Take the first K labels by rank, resolving within-state ties deterministically. -/
def topK (rank : State d → ℕ) (x : Pop d b) : Move b :=
  let order := (List.finRange b.N).mergeSort (fun l r => decide (rank (x l) ≤ rank (x r)))
  ⟨(order.take b.K).toFinset, by
    have h : order.Nodup := (List.nodup_finRange _).mergeSort
    rw [List.toFinset_card_of_nodup (h.sublist (List.take_sublist ..)), List.length_take]
    simp [order, Nat.min_eq_left b.lt.le]⟩

def priority (rank : State d → ℕ) : Policy d b := fun _ x => PMF.pure (topK rank x)
def wip : Policy d b := priority Fin.val

namespace Arm
variable (D : Arm d)

/-- Given the full past and this allocation, all labeled destinations are drawn
simultaneously and independently. Their rows may differ. -/
def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)

def reward (x : Pop d b) (a : Move b) : ℝ :=
  (∑ l, D.r (act a l) (x l)) / b.N

/-- Finite-dimensional laws as expectations of arbitrary cylinder tests.
The test receives all completed state-action pairs and the final observation. -/
def run (π : Policy d b) (test : Past d b → Pop d b → ℝ) :
    ℕ → Past d b → Pop d b → ℝ
  | 0, h, x => test h x
  | n+1, h, x => ∑ a : Move b, (π h x a).toReal *
      ∑ y : Pop d b, D.step x a y * run π test n ((x,a) :: h) y

def expect (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (test : Past d b → Pop d b → ℝ) : ℝ :=
  ∑ x, (ι x).toReal * D.run π test n [] x

def meanReward (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  D.expect π ι n fun h x => ∑ a, (π h x a).toReal * D.reward x a

def cesaro (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, D.meanReward π ι k) / n

def upper (π : Policy d b) (ι : Initial d b) : ℝ := limsup (D.cesaro π ι) atTop
def lower (π : Policy d b) (ι : Initial d b) : ℝ := liminf (D.cesaro π ι) atTop

/-- All causal policies enter the supremum, including those without a limit.
Stationary attainment is a separate obligation. -/
def hard (b : Budget) (ι : Initial d b) : ℝ := ⨆ π : Policy d b, D.upper π ι
def wValue (b : Budget) (ι : Initial d b) : ℝ := D.upper wip ι
def lossW (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.wValue b ι
def lossOpt (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.hard b ι
def gain (b : Budget) (ι : Initial d b) : ℝ := D.hard b ι - D.wValue b ι

def orderValue (rank : State d → ℕ) (b : Budget) (ι : Initial d b) : ℝ :=
  D.upper (priority rank) ι
end Arm

/-- Intervals never relax integrality. A scale is specified on actual budgets. -/
def window (q R : ℝ) (b : Budget) : Prop := |b.beta q| ≤ R
abbrev Quantity (d : ℕ) := (b : Budget) → Initial d b → ℝ

def TwoSided (domain : Budget → Prop) (scale : Budget → ℝ) (v : Quantity d) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → domain b →
    ∀ ι, c * scale b ≤ v b ι ∧ v b ι ≤ C * scale b

def OnWindows (q : ℝ) (scale : Budget → ℝ) (v : Quantity d) : Prop :=
  ∀ R : ℝ, 0 < R → TwoSided (window q R) scale v

def Approaches (q β : ℝ) (B : ℕ → Budget) : Prop :=
  Tendsto (fun n => (B n).N) atTop atTop ∧ Tendsto (fun n => (B n).beta q) atTop (𝓝 β)

end Whittle

/- Whittle.Gaussian -/
namespace Whittle

variable {d : ℕ}

/-- Full zero-sum space with the ambient Euclidean norm. -/
def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

def carriedBy (K : Submodule ℝ (V d)) (μ : Measure (V d)) : Prop :=
  ∀ᵐ x ∂μ, x ∈ K

def catCov (p : V d) : Mat d := Matrix.of fun i k =>
  (if i = k then p i else 0) - p i * p k

namespace Cut
variable (C : Cut d) (D : Arm d)

/-- The two operators on columns in (4.5). -/
def A : V d →ₗ[ℝ] V d := linear (D.transition C.high).transpose
def change (i : State d) : V d := D.row i (!C.high i) - D.row i (C.high i)
def B : V d →ₗ[ℝ] V d := linear (Matrix.of fun i k => C.change D k i)
def drift (x u : V d) : V d := C.A D x + C.B D u

/-- The kernel invisible to every future budget under common actions, (4.9).
The zeroth power includes the current observation. -/
def invisible : Submodule ℝ (V d) :=
  tangent d ⊓ ⨅ n : ℕ, LinearMap.ker ((innerSL ℝ C.H).toLinearMap.comp (C.A D ^ n))

def visible : Submodule ℝ (V d) := tangent d ⊓ (C.invisible D)ᗮ
def proj : V d →L[ℝ] V d := (C.visible D).starProjection

def cov : Mat d := ∑ i, C.p i • catCov (D.row i (C.high i))
def noise : Measure (V d) := multivariateGaussian 0 (C.cov D)

/-- (4.10) is surjectivity after projection. The covariance may be singular on E. -/
def Rank : Prop := ∀ y ∈ C.visible D, ∃ z : V d, C.proj D (linear (C.cov D) z) = y

def actions (β : ℝ) (x : V d) : Set (V d) :=
  {u | (∀ i, 0 ≤ u i) ∧ dot C.s u = β - dot C.H x}

def w (β : ℝ) (x : V d) : V d :=
  max (dot C.H x - β) 0 • e C.j + max (β - dot C.H x) 0 • e C.ell
def f (β : ℝ) (x : V d) : V d := C.drift D x (C.w β x)

def Q (β : ℝ) (h : V d → ℝ) (x : V d) : ℝ :=
  ∫ z, h (C.f D β x + z) ∂C.noise D

/-- Independent, fresh noise under the transition in (4.8). -/
def WInvariant (β : ℝ) (μ : Measure (V d)) : Prop :=
  IsProbabilityMeasure μ ∧ carriedBy (tangent d) μ ∧
  (μ.prod (C.noise D)).map (fun a => C.f D β a.1 + a.2) = μ

def mu (β : ℝ) : Measure (V d) := Classical.epsilon (C.WInvariant D β)
def wCost (ν β : ℝ) (x : V d) : ℝ := dot (C.cost D ν) (C.w β x)
def JW (ν β : ℝ) : ℝ := ∫ x, C.wCost D ν β x ∂C.mu D β
def leadW (ν β : ℝ) : ℝ := C.JW D ν β - C.k D ν β
end Cut

/-- Weak convergence and convergence of every positive absolute moment.
Integrability and probability are explicit to exclude totalized integral defaults. -/
def LawLimit (laws : ℕ → Measure (V d)) (μ : Measure (V d)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ n, IsProbabilityMeasure (laws n)) ∧
  (∀ g : V d → ℝ, Continuous g → (∃ L : ℝ, ∀ x, |g x| ≤ L) →
    Tendsto (fun n => ∫ x, g x ∂laws n) atTop (𝓝 (∫ x, g x ∂μ))) ∧
  ∀ r : ℝ, 0 < r →
    Integrable (fun x => ‖x‖ ^ r) μ ∧ (∀ n, Integrable (fun x => ‖x‖ ^ r) (laws n)) ∧
    Tendsto (fun n => ∫ x, ‖x‖ ^ r ∂laws n) atTop (𝓝 (∫ x, ‖x‖ ^ r ∂μ))

end Whittle

/- Whittle.Control -/
namespace Whittle

/-- A strategic measure records the entire trajectory of states and chosen actions.
The prefix in the independence constraint includes the current decision. -/
abbrev Path (d : ℕ) := ℕ → V d × V d
abbrev ControlLaw (d : ℕ) := Measure (Path d)
abbrev Selector (d : ℕ) := V d → V d
variable {d : ℕ}
def pastThrough (n : ℕ) (ω : Path d) : Fin (n+1) → V d × V d := fun k => ω k.val

namespace Cut
variable (C : Cut d) (D : Arm d)

def innovation (n : ℕ) (ω : Path d) : V d :=
  (ω (n+1)).1 - C.drift D (ω n).1 (ω n).2

/-- Equality of joint laws says that the noise conditional on all observations and
actions so far is exactly N(0,Γ). Randomization is unrestricted. There is no
capacity constraint, integrability restriction or stationarity requirement. -/
def Admissible (β : ℝ) (x : V d) (ρ : ControlLaw d) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ᵐ ω ∂ρ, (ω 0).1 = x) ∧ ∀ n : ℕ,
    (∀ᵐ ω ∂ρ, (ω n).1 ∈ tangent d ∧ (ω n).2 ∈ C.actions β (ω n).1) ∧
    ρ.map (fun ω => (pastThrough n ω, C.innovation D n ω)) =
      (ρ.map (pastThrough n)).prod (C.noise D)

def follows (σ : Selector d) (ρ : ControlLaw d) : Prop :=
  ∀ n, ∀ᵐ ω ∂ρ, (ω n).2 = σ (ω n).1

/-- Nonnegative under (5.1). An infinite expected stage cost stays infinite. -/
def expectedCost (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (dot (C.cost D ν) (ω n).2) ∂ρ

def average (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n, C.expectedCost D ν ρ k) / n

def infUpper (ν β : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ), limsup (C.average D ν ρ) atTop
def infLower (ν β : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ), liminf (C.average D ν ρ) atTop

/-- Theorem 5.1 asserts equality to ofReal JOpt from every x, including zero. -/
def JOpt (ν β : ℝ) : ℝ := (C.infUpper D ν β 0).toReal
def leadOpt (ν β : ℝ) : ℝ := C.JOpt D ν β - C.k D ν β

def discounted (ν β θ : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ),
    ∑' n : ℕ, ENNReal.ofReal θ ^ n * C.expectedCost D ν ρ n

def relative (ν β θ : ℝ) (x : V d) : ℝ :=
  (C.discounted D ν β θ x).toReal - (C.discounted D ν β θ 0).toReal

/-- Locally uniform subsequential limit on E of normalized discounted values. -/
def DiscountLimit (ν β : ℝ) (v : V d → ℝ) : Prop :=
  ∃ θ : ℕ → ℝ, (∀ n, θ n ∈ Set.Ioo 0 1) ∧ Tendsto θ atTop (𝓝 1) ∧
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ x ∈ tangent d, ‖x‖ ≤ R → |C.relative D ν β (θ n) x - v x| < ε

def v (ν β : ℝ) (x : V d) : ℝ :=
  Classical.epsilon (C.DiscountLimit D ν β) ((tangent d).starProjection x)

def smooth (h : V d → ℝ) (m : V d) : ℝ := ∫ z, h (m + z) ∂C.noise D
def objective (ν β : ℝ) (x u : V d) : ℝ :=
  dot (C.cost D ν) u + C.smooth D (C.v D ν β) (C.drift D x u)
def residual (ν β : ℝ) (x u : V d) : ℝ :=
  C.objective D ν β x u - (C.JOpt D ν β + C.v D ν β x)

/-- IsLeast includes attainment on the entire unbounded action set (5.2). -/
def ACOE (ν β : ℝ) : Prop :=
  ∀ x ∈ tangent d, IsLeast (C.objective D ν β x '' C.actions β x)
    (C.JOpt D ν β + C.v D ν β x)

def minimizers (ν β : ℝ) (x : V d) : Set (V d) :=
  {u ∈ C.actions β x | C.residual D ν β x u = 0}
def Selects (ν β : ℝ) (σ : Selector d) : Prop :=
  Measurable σ ∧ ∀ x ∈ tangent d, σ x ∈ C.minimizers D ν β x

def OptimalSelector (ν β : ℝ) (σ : Selector d) : Prop :=
  ∀ x ∈ tangent d, (∃ ρ, C.Admissible D β x ρ ∧ follows σ ρ) ∧
    ∀ ρ, C.Admissible D β x ρ → follows σ ρ →
      Tendsto (C.average D ν ρ) atTop (𝓝 (ENNReal.ofReal (C.JOpt D ν β)))
end Cut

end Whittle

/- Whittle.Comparison -/
namespace Whittle

namespace Cut
variable {d : ℕ} (C : Cut d) (D : Arm d)
def deterministicCosts (ν : ℝ) (x : V d) (n : ℕ) : ℝ :=
  C.wCost D ν 0 ((C.f D 0)^[n] x)
def DW (ν : ℝ) (x : V d) : ℝ := ∑' n, C.deterministicCosts D ν x n

def Improving (ν : ℝ) (x u : V d) : Prop :=
  x ∈ tangent d ∧ u ∈ C.actions 0 x ∧
  dot (C.cost D ν) u + C.DW D ν (C.drift D x u) < C.DW D ν x

def gainCoefficient (ν β : ℝ) : ℝ := C.JW D ν β - C.JOpt D ν β
end Cut

end Whittle

/- Whittle.Counts -/
namespace Whittle

abbrev Counts (d : ℕ) := State d → ℕ
abbrev CountLaw (d : ℕ) := PMF (Counts d)
variable {d : ℕ} {b : Budget}

def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card
def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card
def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N
def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N
def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

def byRank (b : Budget) (rank : State d → ℕ) (m : Counts d) : Counts d :=
  fun i => min (m i) (b.K - ∑ k ∈ Finset.univ.filter (fun k => rank k < rank i), m k)
def wCounts (b : Budget) (m : Counts d) : Counts d := byRank b Fin.val m

/-- Separate independent categorical trials for each state and action.
Aggregating the destinations gives a convolution of multinomial counts. -/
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

/-- Fixed-point equation for the actual finite Markov chain on counts. The support
restriction leaves a finite sum, even if there is more than one closed class. -/
def Invariant (b : Budget) (rank : State d → ℕ) (π : CountLaw d) : Prop :=
  (∀ m ∈ π.support, ValidCounts b m) ∧
  ∀ m', (π m').toReal = ∑' m, (π m).toReal * D.countStep m (byRank b rank m) m'

def StationaryW (b : Budget) (π : CountLaw d) : Prop := D.Invariant b Fin.val π

def StationaryOccupation (b : Budget) (law : PMF (Counts d × Counts d)) : Prop :=
  (∀ z ∈ law.support, Feasible b z.1 z.2) ∧
  ∀ m', ∑' l, (law (m',l)).toReal =
    ∑' z, (law z).toReal * D.countStep z.1 z.2 m'
end Arm

end Whittle

/- Whittle.Scaling -/
namespace Whittle

variable {d : ℕ}
namespace Cut
variable (C : Cut d)
def X (b : Budget) (m : Counts d) : V d := b.t⁻¹ • (proportions b m - C.p)
def changes (m l : Counts d) : Counts d :=
  fun i => if C.high i then m i - l i else l i
def U (b : Budget) (m l : Counts d) : V d :=
  vec fun i => b.t * C.changes m l i
def scaledLaw (b : Budget) (π : CountLaw d) : Measure (V d) := π.toMeasure.map (C.X b)
end Cut

/-- The error is little-o uniformly over all integers in each fixed window and all starts. -/
def FirstOrder (q : ℝ) (L : Quantity d) (a : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ b : Budget,
    n₀ ≤ b.N → window q R b → ∀ ι, |L b ι - b.t * a (b.beta q)| ≤ ε * b.t

def Quadratic (q : ℝ) (L : Quantity d) (a : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget,
    n₀ ≤ b.N → window q R b → ∀ ι, |L b ι - b.t * a (b.beta q)| ≤ M * b.t^2

end Whittle

namespace Whittle

/-- Equations (6.1)–(6.3) and Proposition 6.1, pp. 20–21. The residual test
needs full projected support for the everywhere implication. -/
theorem theorem_6_1 :
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) (ν : ℝ),
    D.Standard → C.Singular D → D.Uniform C.q C.p → C.Strict D ν →
    FirstOrder C.q D.gain (C.gainCoefficient D ν) ∧
    (∀ β, C.gainCoefficient D ν β =
      ∫ x, C.residual D ν β x (C.w β x) ∂C.mu D β) ∧
    (∀ x ∈ tangent d, Summable (C.deterministicCosts D ν x)) ∧
    (C.Rank D →
      Quadratic C.q D.gain (C.gainCoefficient D ν) ∧
      (∀ β, C.JW D ν β = C.JOpt D ν β ↔
        ∀ x ∈ tangent d, C.w β x ∈ C.minimizers D ν β x) ∧
      ((∃ x u, C.Improving D ν x u) →
        (∀ β, C.JOpt D ν β < C.JW D ν β) ∧ OnWindows C.q Budget.t D.gain)) := by
  sorry

end Whittle
