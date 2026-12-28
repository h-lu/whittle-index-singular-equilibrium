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

def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)

def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)

def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p

end Arm

structure Cut (d : ℕ) where
  q : ℝ
  p : V d
  j : State d
  ell : State d

def atCut (q : ℝ) (p : V d) (j : State d) : Prop := (∑ i ∈ Finset.Iic j, p i) = q

namespace Cut

variable (C : Cut d) (D : Arm d)

def Singular : Prop :=
  D.Fixed C.q C.p ∧ C.ell.val = C.j.val + 1 ∧ atCut C.q C.p C.j

def high (i : State d) : Bool := decide (i ≤ C.j)

def H : V d := vec fun i => bit (C.high i)

def s : V d := vec fun i => 1 - natReal 2 * C.H i

def cost (ν : ℝ) : V d := vec fun i => D.slack ν i (!C.high i)

def Strict (ν : ℝ) : Prop :=
  ν ∈ Set.Ioo (D.index C.ell) (D.index C.j) ∧ ∀ i, 0 < C.cost D ν i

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

end Budget

variable {d : ℕ} {b : Budget}

namespace Arm

variable (D : Arm d)

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

def catCov (p : V d) : Mat d := Matrix.of fun i k =>
  (if i = k then p i else 0) - p i * p k

namespace Cut

variable (C : Cut d) (D : Arm d)

def A : V d →ₗ[ℝ] V d := linear (D.transition C.high).transpose

def change (i : State d) : V d := D.row i (!C.high i) - D.row i (C.high i)

def B : V d →ₗ[ℝ] V d := linear (Matrix.of fun i k => C.change D k i)

def drift (x u : V d) : V d := C.A D x + C.B D u

def invisible : Submodule ℝ (V d) :=
  tangent d ⊓ ⨅ n : ℕ, LinearMap.ker ((innerSL ℝ C.H).toLinearMap.comp (C.A D ^ n))

def cov : Mat d := ∑ i, C.p i • catCov (D.row i (C.high i))

def noise : Measure (V d) := multivariateGaussian 0 (C.cov D)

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

variable {d : ℕ} (C : Cut d) (D : Arm d)

def resolvent (x : V d) : V d := ∑' n : ℕ, (C.A D ^ n) x

def psi (x : V d) : ℝ := dot C.H (resolvent C D x)

def gamma : V d := vec fun i => C.s i + psi C D (C.change D i)

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev Path (d : ℕ) := ℕ → V d × V d

abbrev ControlLaw (d : ℕ) := Measure (Path d)

abbrev Selector (d : ℕ) := V d → V d

variable {d : ℕ}

def pastThrough (n : ℕ) (ω : Path d) : Fin (n+1) → V d × V d := fun k => ω k.val

namespace Cut

variable (C : Cut d) (D : Arm d)

def innovation (n : ℕ) (ω : Path d) : V d :=
  (ω (n+1)).1 - C.drift D (ω n).1 (ω n).2

def Admissible (β : ℝ) (x : V d) (ρ : ControlLaw d) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ᵐ ω ∂ρ, (ω 0).1 = x) ∧ ∀ n : ℕ,
    (∀ᵐ ω ∂ρ, (ω n).1 ∈ tangent d ∧ (ω n).2 ∈ C.actions β (ω n).1) ∧
    ρ.map (fun ω => (pastThrough n ω, C.innovation D n ω)) =
      (ρ.map (pastThrough n)).prod (C.noise D)

def follows (σ : Selector d) (ρ : ControlLaw d) : Prop :=
  ∀ n, ∀ᵐ ω ∂ρ, (ω n).2 = σ (ω n).1

def expectedCost (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (dot (C.cost D ν) (ω n).2) ∂ρ

def average (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n, C.expectedCost D ν ρ k) / n

def infUpper (ν β : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ), limsup (C.average D ν ρ) atTop

def JOpt (ν β : ℝ) : ℝ := (C.infUpper D ν β 0).toReal

def discounted (ν β θ : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ),
    ∑' n : ℕ, ENNReal.ofReal θ ^ n * C.expectedCost D ν ρ n

def relative (ν β θ : ℝ) (x : V d) : ℝ :=
  (C.discounted D ν β θ x).toReal - (C.discounted D ν β θ 0).toReal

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

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ} {b : Budget}

namespace Cut

variable (C : Cut d)

def tau (x : V d) : ℝ := sSup (Set.range fun i => -x i / C.p i)

def residualMass (x : V d) : V d := x + C.tau x • C.p

def returnChanges (x : V d) : V d := vec fun i => |C.q - C.H i| * C.residualMass x i

def returnDrift (D : Arm d) (x : V d) : V d :=
  let S := (1 - C.q) • D.P false + C.q • D.P true
  linear S.transpose (C.residualMass x) - C.tau x • C.p

def ReturnBlock (D : Arm d) (h : ℕ) : Prop :=
  0 < h ∧ ∃ k : ℕ, 0 < k ∧ k ∣ h ∧
    ∀ x ∈ tangent d, ‖(C.returnDrift D)^[k] x‖ ≤ ‖x‖ / natReal 2

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

abbrev Observation (d n : ℕ) := (Fin n → V d × V d) × V d

abbrev Feedback (d : ℕ) := (n : ℕ) → Kernel (Observation d n) (V d)

def obs (n : ℕ) (ω : Path d) : Observation d n := (fun i => ω i.val, (ω n).1)

def Uses (κ : Feedback d) (ρ : ControlLaw d) : Prop :=
  ∀ n : ℕ, ρ.map (fun ω => (obs n ω, (ω n).2)) =
    (ρ.map (obs n)).bind (fun h => (κ n h).map (fun u => (h,u)))

def Allowed (β : ℝ) (κ : Feedback d) : Prop :=
  ∀ n, IsMarkovKernel (κ n) ∧
    ∀ h, h.2 ∈ tangent d → ∀ᵐ u ∂κ n h, u ∈ C.actions β h.2

def ExtensionGoal : Prop := ∀ d : ℕ,
  (∀ σ : tangent d → V d, Measurable σ →
    ∃ f : Selector d, Measurable f ∧ ∀ x : tangent d, f x = σ x) ∧
  ∀ f : Selector d, Measurable f → Measurable (fun x : tangent d => f x)

def CausalRepresentationGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → ∀ β x, x ∈ tangent d →
    (∀ ρ, C.Admissible D β x ρ → ∃ κ, Allowed C β κ ∧ Uses κ ρ) ∧
    (∀ κ, Allowed C β κ → ∃! ρ, C.Admissible D β x ρ ∧ Uses κ ρ) ∧
    (∀ σ : Selector d, Measurable σ → (∀ y ∈ tangent d, σ y ∈ C.actions β y) →
      ∃! ρ, C.Admissible D β x ρ ∧ Cut.follows σ ρ)

def TrackingGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  (∃ L, LipschitzOnWith L (C.returnDrift D) (tangent d)) ∧
  (∃ k : ℕ, C.ReturnBlock D k) ∧
  ∃ M : ℝ, 0 < M ∧ ∀ x ∈ tangent d, C.returnChanges x ∈ C.actions 0 x ∧
    C.drift D x (C.returnChanges x) = C.returnDrift D x ∧
    (∀ a : ℝ, 0 ≤ a → C.returnDrift D (a • x) = a • C.returnDrift D x) ∧
    ‖C.returnChanges x‖ ≤ M * ‖x‖ ∧
    Summable (fun n : ℕ => ‖(C.returnDrift D)^[n] x‖) ∧
    (∑' n : ℕ, ‖(C.returnDrift D)^[n] x‖) ≤ M * ‖x‖ ∧
    (∀ δ : ℝ, ∀ n : ℕ, ‖(fun y => C.returnDrift D y + C.B D (C.w δ 0))^[n] x‖ ≤
      M * (‖x‖ + |δ|)) ∧
    ∀ β δ y, y ∈ tangent d → ∀ u ∈ C.actions β y,
      u + C.returnChanges x + C.w δ 0 ∈ C.actions (β + δ) (y + x)

def discountedRho (ν β θ : ℝ) : ℝ := (1 - θ) * (C.discounted D ν β θ 0).toReal

def discountedObjective (ν β θ : ℝ) (x u : V d) : ℝ :=
  dot (C.cost D ν) u + θ * C.smooth D (C.relative D ν β θ) (C.drift D x u)

def l1 (x : V d) : ℝ := ∑ i, |x i|

def DiscountedGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
  ∀ R : ℝ, 0 < R → ∃ L M, (0 : ℝ) < M ∧ ∀ β : ℝ, |β| ≤ R →
    Tendsto (discountedRho C D ν β) (𝓝[<] 1) (𝓝 (C.JOpt D ν β)) ∧
    ∀ θ ∈ Set.Ioo (0:ℝ) 1, let v := C.relative D ν β θ
    0 ≤ discountedRho C D ν β θ ∧ discountedRho C D ν β θ ≤ M ∧
    ConvexOn ℝ (tangent d : Set (V d)) v ∧ LipschitzOnWith L v (tangent d) ∧
    ∀ x ∈ tangent d, (∀ z ∈ C.invisible D, v (x+z) = v x) ∧
      C.discounted D ν β θ x < ⊤ ∧
      IsLeast (discountedObjective C D ν β θ x '' C.actions β x)
        (discountedRho C D ν β θ + v x)

def Lemma_5_2 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∀ R : ℝ, 0 < R →
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
      ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ tangent d, -M - ε * ‖x‖ ≤ C.relative D ν β θ x) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R → ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ tangent d,
      ∀ u ∈ C.actions β x, (∀ w ∈ C.actions β x,
        discountedObjective C D ν β θ x u ≤ discountedObjective C D ν β θ x w) →
        l1 u ≤ M * (1 + ‖x‖)

def stableNorm (x : V d) : ℝ := ∑' n : ℕ, ‖(C.A D ^ n) x‖

def lyapunov (ν β a b : ℝ) (x : V d) : ℝ := C.v D ν β x + a * stableNorm C D x + b

def DriftGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
  ∀ R : ℝ, 0 < R → ∃ a b M r : ℝ, 0 < a ∧ 0 < M ∧ 0 < r ∧ r < 1 ∧
    ∀ β : ℝ, |β| ≤ R → let L := lyapunov C D ν β a b
    ∀ x ∈ tangent d, Summable (fun n : ℕ => ‖(C.A D ^ n) x‖) ∧
      (1 + ‖x‖) / M ≤ L x ∧ L x ≤ M * (1 + ‖x‖) ∧
      (∀ y ∈ tangent d, |L x - L y| ≤ M * ‖x-y‖) ∧
      ∀ u ∈ C.actions β x, 0 ≤ C.residual D ν β x u ∧
        L (C.drift D x u) ≤ r * L x + M + C.residual D ν β x u ∧
        l1 u ≤ M * (1 + ‖x‖ + C.residual D ν β x u)

def Balanced (β : ℝ) (ρ : Measure (V d × V d)) : Prop :=
  IsProbabilityMeasure ρ ∧ Integrable (fun z => ‖z.1‖ + ‖z.2‖) ρ ∧
    (∀ᵐ z ∂ρ, z.1 ∈ tangent d ∧ z.2 ∈ C.actions β z.1) ∧
    (ρ.prod (C.noise D)).map (fun z => C.drift D z.1.1 z.1.2 + z.2) = ρ.fst

def EndpointObstructionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    Integrable (fun z => (psi C D z)^2) (C.noise D) ∧
    0 < (∫ z, (psi C D z)^2 ∂C.noise D) ∧
    ∀ β : ℝ, let sign : ℝ := if 0 ≤ β then 1 else -1
    let price := if 0 ≤ β then D.index C.ell else D.index C.j
    (∀ i, C.cost D price i = 0 → 0 < sign * gamma C D i) ∧
    ∀ ρ, Balanced C D β ρ → 0 < (∫ z, dot (C.cost D price) z.2 ∂ρ)

def SignedDriftGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ,
      let σ : ℝ := if 0 ≤ β then 1 else -1
      let price := if 0 ≤ β then D.index C.ell else D.index C.j
      let scalar := fun x => σ * psi C D x
      ∀ x ∈ tangent d, ∀ u ∈ C.actions β x, dot (C.cost D price) u = 0 →
        a * l1 u ≤ σ * dot (gamma C D) u ∧
        ∀ z ∈ tangent d, scalar (C.drift D x u + z) =
          scalar x - |β| + σ * dot (gamma C D) u + scalar z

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

theorem supportAverage : Whittle.Support.ExtensionGoal ∧
  Whittle.Support.CausalRepresentationGoal ∧
  Whittle.Support.TrackingGoal ∧
  Whittle.Support.DiscountedGoal ∧
  Whittle.Support.Lemma_5_2 ∧
  Whittle.Support.DriftGoal ∧
  Whittle.Support.EndpointObstructionGoal ∧
  Whittle.Support.SignedDriftGoal := by
  sorry

end Whittle.Proofs
