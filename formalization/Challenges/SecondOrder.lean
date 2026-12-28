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

/-! # Theorem 7.1 • second-order expansions and comparison at equal first costs -/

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

/- Whittle.Implementation -/
namespace Whittle

variable {d : ℕ} {b : Budget}

/-- Raise only nonintegral coordinates, and only on the required side of the signed
constraint. Exact totals come from the chosen K-element move. -/
def rounding (z sign : V d) (target : ℝ) (l : Counts d) : Prop :=
  let f := vec fun i => (⌊z i⌋₊ : ℝ)
  let deficit := target - dot sign f
  dot sign (vec fun i => l i) = target ∧
  ∀ i, l i = ⌊z i⌋₊ ∨
    (l i = ⌊z i⌋₊ + 1 ∧ f i < z i ∧ 0 < sign i * deficit)

namespace Cut
variable (C : Cut d)

def tau (x : V d) : ℝ := sSup (Set.range fun i => -x i / C.p i)
def residualMass (x : V d) : V d := x + C.tau x • C.p
def returnChanges (x : V d) : V d := vec fun i => |C.q - C.H i| * C.residualMass x i
def returnDrift (D : Arm d) (x : V d) : V d :=
  let S := (1 - C.q) • D.P false + C.q • D.P true
  linear S.transpose (C.residualMass x) - C.tau x • C.p

/-- Retain the aligned threshold mass. On the remainder, activate fraction q.
Correct to K/N within capacities in state order, before rounding active counts. -/
def returnPlan (b : Budget) (m : Counts d) : V d :=
  let p := proportions b m
  let x := p - C.p
  let a := vec fun i => (1 - C.tau x) * C.H i * C.p i + C.q * C.residualMass x i
  vec fun i => b.N * (a i + Arm.allocation (b.alpha - C.q) (p - a) i -
    Arm.allocation (C.q - b.alpha) a i)

/-- Remaining compulsory steps before the next decision. A far decision starts
a block of length h, including that decision's step. -/
def timer (r : ℝ) (h : ℕ) : Past d b → ℕ
  | [] => 0
  | (x, _) :: hist =>
    let left := timer r h hist
    if 0 < left then left - 1
    else if r / b.t < ‖C.X b (counts x)‖ then h - 1 else 0

def Implements (b : Budget) (σ : Selector d) (r : ℝ) (h : ℕ) (π : Policy d b) : Prop :=
  ∃ table : ℕ → Counts d → Counts d, ∀ hist x, ∀ a ∈ (π hist x).support,
    let m := counts x
    let l := activeCounts x a
    let left := C.timer r h hist
    l = table left m ∧ Feasible b m l ∧
    if left = 0 ∧ ‖C.X b m‖ ≤ r / b.t then
      rounding (b.t⁻¹ • σ (C.X b m)) C.s
        ((b.K : ℝ) - ∑ i, C.H i * m i) (C.changes m l)
    else rounding (C.returnPlan b m) (vec fun _ => 1) b.K l

def ReturnBlock (D : Arm d) (h : ℕ) : Prop :=
  0 < h ∧ ∃ k : ℕ, 0 < k ∧ k ∣ h ∧
    ∀ x ∈ tangent d, ‖(C.returnDrift D)^[k] x‖ ≤ ‖x‖ / natReal 2

/-- A single implemented policy for all initial laws. Its expected Cesàro
averages converge and its per-arm relaxation loss obeys the stated test. -/
def Achieves (D : Arm d) (b : Budget) (σ : Selector d) (r : ℝ) (h : ℕ)
    (test : ℝ → Prop) : Prop :=
  ∃ π, C.Implements b σ r h π ∧ ∀ ι : Initial d b,
    Tendsto (D.cesaro π ι) atTop (𝓝 (D.upper π ι)) ∧
    test (D.relaxed b.alpha - D.upper π ι)

open Classical in
def kappa (D : Arm d) : ℝ := if C.Rank D then 1 else ratio 1 2
end Cut

end Whittle

/- Whittle.Second -/
namespace Whittle

variable {d : ℕ}

def catThird (p : V d) (i j k : State d) : ℝ :=
  ∑ l, p l * (e l i - p i) * (e l j - p j) * (e l k - p k)

def contract2 (S : Mat d) (h : V d → ℝ) (m : V d) : ℝ :=
  ∑ i, ∑ j, S i j * iteratedFDeriv ℝ 2 h m ![e i, e j]
def contract3 (T : State d → State d → State d → ℝ) (h : V d → ℝ) (m : V d) : ℝ :=
  ∑ i, ∑ j, ∑ k, T i j k * iteratedFDeriv ℝ 3 h m ![e i, e j, e k]

namespace Cut
variable (C : Cut d) (D : Arm d)

def baseCov (i : State d) : Mat d := catCov (D.row i (C.high i))
def deltaCov (i : State d) : Mat d := catCov (D.row i (!C.high i)) - C.baseCov D i
def dotCov (x u : V d) : Mat d :=
  (∑ i, x i • C.baseCov D i) + ∑ i, u i • C.deltaCov D i

def third (i j k : State d) : ℝ :=
  ∑ l, C.p l * catThird (D.row l (C.high l)) i j k

/-- Extend the quotient convolution constantly on orthogonal fibers before
taking derivatives. Its restriction to E is the paper's smoothed bias. -/
def projectedSmooth (h : V d → ℝ) (m : V d) : ℝ :=
  C.smooth D (h ∘ C.proj D) (C.proj D m)

/-- The two terms of (7.2). The categorical tensors live in the tangent space. -/
def correction (h : V d → ℝ) (x u : V d) : ℝ :=
  let H := C.projectedSmooth D h
  let m := C.drift D x u
  contract2 (C.dotCov D x u) H m / natReal 2 + contract3 (C.third D) H m / natReal 6

/-- Centered Poisson series of Lemma 4.4. -/
def wSeries (ν β : ℝ) (x : V d) (n : ℕ) : ℝ :=
  (C.Q D β)^[n] (C.wCost D ν β) x - C.JW D ν β
def hW (ν β : ℝ) (x : V d) : ℝ := ∑' n, C.wSeries D ν β x n
def wIntegrand (ν β : ℝ) (x : V d) : ℝ :=
  C.correction D (C.hW D ν β) x (C.w β x)
def SW (ν β : ℝ) : ℝ := ∫ x, C.wIntegrand D ν β x ∂C.mu D β

/-- The full state-action occupation set in (7.5), allowing randomized minimizers.
Only finite first moments are required. The successor uses independent full noise. -/
def occupations (ν β : ℝ) : Set (Measure (V d × V d)) :=
  {ρ | IsProbabilityMeasure ρ ∧
    Integrable (fun z => ‖z.1‖ + ‖z.2‖) ρ ∧
    (∀ᵐ z ∂ρ, z.1 ∈ tangent d ∧ z.2 ∈ C.minimizers D ν β z.1) ∧
    (ρ.prod (C.noise D)).map (fun z => C.drift D z.1.1 z.1.2 + z.2) = ρ.fst}

def optIntegrand (ν β : ℝ) (z : V d × V d) : ℝ :=
  C.correction D (C.v D ν β) z.1 z.2
def secondValues (ν β : ℝ) : Set ℝ :=
  (fun ρ => ∫ z, C.optIntegrand D ν β z ∂ρ) '' C.occupations D ν β
def SOpt (ν β : ℝ) : ℝ := sInf (C.secondValues D ν β)

def EndpointUnique : Prop :=
  ∀ i, (i = C.j ∨ i = C.ell) → ∀ k, C.cost D (D.index i) k = 0 ↔ k = i
end Cut

end Whittle

/- Whittle.Selection -/
namespace Whittle

inductive Branch where
  | priority
  | optimum

namespace Cut
variable {d : ℕ} (C : Cut d) (D : Arm d)

def bias (ν β : ℝ) : Branch → V d → ℝ
  | .priority => C.hW D ν β
  | .optimum => C.v D ν β

def face (ν β : ℝ) (i : Branch) (y : V d) : Set (V d) :=
  match i with
  | .priority => {C.w β y}
  | .optimum => C.minimizers D ν β y

/-- The choice here only defines F. Common projected mean for all minimizers
and nonemptiness of the face must be proved. -/
def projectedMean (ν β : ℝ) (i : Branch) (y : V d) : V d :=
  C.proj D (C.drift D y (Classical.epsilon (fun u => u ∈ C.face D ν β i y)))

def nextY (ν β : ℝ) (i : Branch) (y z : V d) : V d :=
  C.projectedMean D ν β i y + C.proj D z
def Ykernel (ν β : ℝ) (i : Branch) (g : V d → ℝ) (y : V d) : ℝ :=
  ∫ z, g (C.nextY D ν β i y z) ∂C.noise D

def YInvariant (ν β : ℝ) (i : Branch) (π : Measure (V d)) : Prop :=
  IsProbabilityMeasure π ∧ carriedBy (C.visible D) π ∧
  (π.prod (C.noise D)).map (fun z => C.nextY D ν β i z.1 z.2) = π

/-- a(y) takes the full state vector, including directions in K. -/
def stateRow (ν β : ℝ) (i : Branch) (y x : V d) : ℝ :=
  contract2 (∑ k, x k • C.baseCov D k) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 2

def actionRow (ν β : ℝ) (i : Branch) (y u : V d) : ℝ :=
  contract2 (∑ k, u k • C.deltaCov D k) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 2

def skewTerm (ν β : ℝ) (i : Branch) (y : V d) : ℝ :=
  contract3 (C.third D) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 6

/-- Apply I - p 1ᵀ before powering, as on p. 26. This acts identically on E
and kills the stationary direction. It is different from the budget projection. -/
def center (x : V d) : V d := x - mass x • C.p
def rowSeries (ν β : ℝ) (i : Branch) (y x : V d) (n : ℕ) : ℝ :=
  (C.Ykernel D ν β i)^[n] (fun z => C.stateRow D ν β i z ((C.A D ^ n) (C.center x))) y

def B0 (ν β : ℝ) (i : Branch) (y x : V d) : ℝ := ∑' n, C.rowSeries D ν β i y x n
def d0 (ν β : ℝ) (i : Branch) (y u : V d) : ℝ :=
  C.actionRow D ν β i y u +
    C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.B D u)) y

/-- The random row and its argument share the *same* innovation. -/
def cross (ν β : ℝ) (i : Branch) (y z : V d) : ℝ :=
  C.B0 D ν β i (C.nextY D ν β i y z) z

def linearValues (ν β : ℝ) (i : Branch) (y : V d) : Set ℝ :=
  C.d0 D ν β i y '' C.face D ν β i y

def secondCost (ν β : ℝ) (i : Branch) (y : V d) : ℝ :=
  C.skewTerm D ν β i y + (∫ z, C.cross D ν β i y z ∂C.noise D) +
    sInf (C.linearValues D ν β i y)

def LinearSelects (ν β : ℝ) (σ : Selector d) : Prop :=
  C.Selects D ν β σ ∧ ∀ x ∈ tangent d,
    let y := C.proj D x
    σ y = σ x ∧ IsLeast (C.linearValues D ν β .optimum y) (C.d0 D ν β .optimum y (σ x))

/-- Independent content of the reduction. Existence and attainment are conclusions. -/
def LinearFormula (ν β : ℝ) (i : Branch) (S : ℝ) : Prop :=
  (∀ y ∈ C.visible D, (∀ x, Summable (C.rowSeries D ν β i y x)) ∧
    Integrable (C.cross D ν β i y) (C.noise D) ∧
    IsLeast (C.linearValues D ν β i y) (sInf (C.linearValues D ν β i y))) ∧
  ∃ π, C.YInvariant D ν β i π ∧ (∀ π', C.YInvariant D ν β i π' → π' = π) ∧
    Integrable (C.secondCost D ν β i) π ∧ S = ∫ y, C.secondCost D ν β i y ∂π
end Cut

end Whittle

namespace Whittle

open scoped ContDiff

/-- Theorem 7.1, pp. 24–29. Separate implications for the WIP and optimal branches.
Only the comparison uses both hypotheses at a common strict price. -/
theorem theorem_7_1 :
  ∀ (d : ℕ) (D : Arm d) (C : Cut d),
    D.Standard → C.Singular D → C.Rank D →
    (D.Uniform C.q C.p → ∀ ν ∈ C.prices D,
      (∀ β : ℝ,
        C.WInvariant D β (C.mu D β) ∧
        (∀ x ∈ tangent d, Summable (C.wSeries D ν β x)) ∧
        ContDiff ℝ ∞ (C.projectedSmooth D (C.hW D ν β)) ∧
        Integrable (C.wIntegrand D ν β) (C.mu D β) ∧
        C.LinearFormula D ν β .priority (C.SW D ν β)) ∧
      Continuous (C.SW D ν) ∧
      ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ,
        ∀ b : Budget, n₀ ≤ b.N → window C.q R b → ∀ ι,
          |D.lossW b ι - b.t * C.leadW D ν (b.beta C.q) -
            b.t^2 * C.SW D ν (b.beta C.q)| ≤ M * b.t^3) ∧
    (∀ ν : ℝ, C.Strict D ν →
      (∀ β : ℝ,
        C.DiscountLimit D ν β (C.v D ν β) ∧ C.ACOE D ν β ∧
        ContDiff ℝ ∞ (C.projectedSmooth D (C.v D ν β)) ∧
        (∀ ρ ∈ C.occupations D ν β, Integrable (C.optIntegrand D ν β) ρ) ∧
        IsLeast (C.secondValues D ν β) (C.SOpt D ν β) ∧
        C.LinearFormula D ν β .optimum (C.SOpt D ν β) ∧
        ∃ σ, C.LinearSelects D ν β σ) ∧
      Continuous (C.SOpt D ν) ∧
      ∀ R : ℝ, 0 < R → ∃ δ M r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ 0 < r ∧
        ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
          let β := b.beta C.q
          let approx := b.t * C.leadOpt D ν β + b.t^2 * C.SOpt D ν β
          let err := M * b.t ^ (natReal 2 + δ)
          (∀ ι, |D.lossOpt b ι - approx| ≤ err) ∧
          ∀ σ, C.LinearSelects D ν β σ →
            C.Achieves D b σ r h (fun L => |L - approx| ≤ err)) ∧
    (D.Uniform C.q C.p → ∀ ν : ℝ, C.Strict D ν → ∀ β : ℝ,
      C.JW D ν β = C.JOpt D ν β →
        C.SOpt D ν β ≤ C.SW D ν β ∧
        (C.EndpointUnique D → C.SW D ν β = C.SOpt D ν β)) := by
  sorry

end Whittle
