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

set_option maxHeartbeats 0

set_option linter.auxLemma false

set_option linter.unusedVariables false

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

def Uniform (q : ℝ) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖(D.fluid q)^[n] m - p‖ < ε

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

def prices : Set ℝ := Set.Icc (D.index C.ell) (D.index C.j)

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

def t : ℝ := (Real.sqrt b.N)⁻¹

def beta (q : ℝ) : ℝ := ((b.K : ℝ) - b.N * q) / Real.sqrt b.N

end Budget

variable {d : ℕ} {b : Budget}

namespace Arm

variable (D : Arm d)

end Arm

def window (q R : ℝ) (b : Budget) : Prop := |b.beta q| ≤ R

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

def groupSize (m l : Counts d) (i : State d) (a : Bool) : ℕ :=
  if a then l i else m i - l i

abbrev Draws (m l : Counts d) :=
  (i : State d) → (a : Bool) → Fin (groupSize m l i a) → State d

namespace Arm

variable (D : Arm d)

def drawWeight {m l : Counts d} (y : Draws m l) : ℝ :=
  ∏ i, ∏ a, ∏ r, D.P a i (y i a r)

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

def carriedBy (K : Submodule ℝ (V d)) (μ : Measure (V d)) : Prop :=
  ∀ᵐ x ∂μ, x ∈ K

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

def visible : Submodule ℝ (V d) := tangent d ⊓ (C.invisible D)ᗮ

def proj : V d →L[ℝ] V d := (C.visible D).starProjection

def cov : Mat d := ∑ i, C.p i • catCov (D.row i (C.high i))

def noise : Measure (V d) := multivariateGaussian 0 (C.cov D)

def Rank : Prop := ∀ y ∈ C.visible D, ∃ z : V d, C.proj D (linear (C.cov D) z) = y

def actions (β : ℝ) (x : V d) : Set (V d) :=
  {u | (∀ i, 0 ≤ u i) ∧ dot C.s u = β - dot C.H x}

def w (β : ℝ) (x : V d) : V d :=
  max (dot C.H x - β) 0 • e C.j + max (β - dot C.H x) 0 • e C.ell

def f (β : ℝ) (x : V d) : V d := C.drift D x (C.w β x)

def Q (β : ℝ) (h : V d → ℝ) (x : V d) : ℝ :=
  ∫ z, h (C.f D β x + z) ∂C.noise D

def WInvariant (β : ℝ) (μ : Measure (V d)) : Prop :=
  IsProbabilityMeasure μ ∧ carriedBy (tangent d) μ ∧
  (μ.prod (C.noise D)).map (fun a => C.f D β a.1 + a.2) = μ

def mu (β : ℝ) : Measure (V d) := Classical.epsilon (C.WInvariant D β)

def wCost (ν β : ℝ) (x : V d) : ℝ := dot (C.cost D ν) (C.w β x)

def JW (ν β : ℝ) : ℝ := ∫ x, C.wCost D ν β x ∂C.mu D β

end Cut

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

abbrev Path (d : ℕ) := ℕ → V d × V d

abbrev ControlLaw (d : ℕ) := Measure (Path d)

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

def expectedCost (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (dot (C.cost D ν) (ω n).2) ∂ρ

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

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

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

def projectedSmooth (h : V d → ℝ) (m : V d) : ℝ :=
  C.smooth D (h ∘ C.proj D) (C.proj D m)

def wSeries (ν β : ℝ) (x : V d) (n : ℕ) : ℝ :=
  (C.Q D β)^[n] (C.wCost D ν β) x - C.JW D ν β

def hW (ν β : ℝ) (x : V d) : ℝ := ∑' n, C.wSeries D ν β x n

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def drawLaw {α : Type} [MeasurableSpace α] {m l : Counts d} (f : Draws m l → α) : Measure α :=
  Measure.sum fun y : Draws m l => ENNReal.ofReal (D.drawWeight y) • Measure.dirac (f y)

def part (b : Budget) (changed : Bool) {m l : Counts d} (y : Draws m l) : V d :=
  b.t • ∑ i, let a := if changed then !C.high i else C.high i
             ∑ r, (e (y i a r) - D.row i a)

def partLaw (b : Budget) (m l : Counts d) (changed : Bool) : Measure (V d) :=
  drawLaw D (fun y : Draws m l => part C D b changed y)

def size (x u : V d) : ℝ := 1 + ‖x‖ + ‖u‖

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

def bias (ν β : ℝ) : Branch → V d → ℝ
  | .priority => C.hW D ν β
  | .optimum => C.v D ν β

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

abbrev _root_.Whittle.Support.BranchData.match_1.{u_1} : (motive : Whittle.Branch → Sort u_1) →
  (i : Whittle.Branch) →
    (h_1 : (_ : Unit) → motive Whittle.Branch.priority) → (h_2 : (_ : Unit) → motive Whittle.Branch.optimum) → motive i :=
fun (motive : Whittle.Branch → Sort u_1) (i : Whittle.Branch) (h_1 : (_ : Unit) → motive Whittle.Branch.priority)
    (h_2 : (_ : Unit) → motive Whittle.Branch.optimum) =>
  @Whittle.Branch.casesOn.{u_1} (fun (x : Whittle.Branch) => motive x) i (h_1 Unit.unit) (h_2 Unit.unit)

def _root_.Whittle.Support.BranchData : {d : Nat} → (C : Whittle.Cut d) → (D : Whittle.Arm d) → (ν : Real) → (i : Whittle.Branch) → Prop :=
fun {d : Nat} (C : Whittle.Cut d) (D : Whittle.Arm d) (ν : Real) (i : Whittle.Branch) =>
  And (@Whittle.Arm.Standard d D)
    (And (@Whittle.Cut.Singular d C D)
      (And (@Whittle.Cut.Rank d C D)
        (Whittle.Support.BranchData.match_1.{1} (fun (i : Whittle.Branch) => Prop) i
          (fun (_ : Unit) =>
            And (@Whittle.Arm.Uniform d D (@Whittle.Cut.q d C) (@Whittle.Cut.p d C))
              (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Whittle.Cut.prices d C D) ν))
          fun (_ : Unit) => @Whittle.Cut.Strict d C D ν)))

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Support.Lattice

variable {d k : ℕ} (C : Cut d) (D : Arm d)

def adjacent (i j : State d) : Prop :=
  ∃ l, 0 < D.P (C.high l) l i ∧ 0 < D.P (C.high l) l j

structure Roots (d k : ℕ) where
  root : State d → State d
  vertex : State k → State d

namespace Roots

variable (R : Roots d k)

def coordinates (x : V d) : V k := vec fun j => x (R.vertex j)

def lift (z : V k) : V d :=
  ∑ j, z j • (e (R.vertex j) - e (R.root (R.vertex j)))

def Valid : Prop :=
  (∀ i, R.root (R.root i) = R.root i) ∧
  (∀ i j, R.root i = R.root j ↔ Relation.EqvGen (adjacent C D) i j) ∧
  Function.Injective R.vertex ∧ Set.range R.vertex = {i | R.root i ≠ i}

def density (φ : V k → ℝ) : Prop :=
  (∀ z, 0 < φ z) ∧ ContDiff ℝ ∞ φ ∧ Integrable φ ∧
  (C.noise D).map R.coordinates = volume.withDensity (fun z => ENNReal.ofReal (φ z))

def shift (b : Budget) (m l : Counts d) : V k :=
  -b.t • ∑ i, (groupSize m l i (C.high i) : ℝ) • R.coordinates (D.row i (C.high i))

def nodes (b : Budget) (m l : Counts d) : Set (V k) :=
  Set.range (fun n : State k → ℤ => R.shift C D b m l + b.t • vec (fun j => (n j : ℝ)))

end Roots

theorem _root_.Whittle.Support.Lattice.CoordinatesGoal._proof_1 : ∀ (d : Nat),
  @MeasureTheory.OuterMeasureClass.{0, 0}
    (@MeasureTheory.Measure.{0} (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
            (@AddMonoidWithOne.toNatCast.{0} ENNReal
              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
            PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → Real)
        (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
          Real.measurableSpace)))
    (Whittle.V d)
    (@MeasureTheory.Measure.instFunLike.{0} (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
            (@AddMonoidWithOne.toNatCast.{0} ENNReal
              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
            PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → Real)
        (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
          Real.measurableSpace))) :=
fun (d : Nat) =>
  @MeasureTheory.Measure.instOuterMeasureClass.{0} (Whittle.V d)
    (@WithLp.measurableSpace.{0}
      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
          (@AddMonoidWithOne.toNatCast.{0} ENNReal
            (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
          PiLp.innerProductSpace._proof_1))
      ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
      (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
        Real.measurableSpace))

def _root_.Whittle.Support.Lattice.CoordinatesGoal : Prop :=
∀ (d : Nat) (D : Whittle.Arm d) (C : Whittle.Cut d),
  @Whittle.Arm.Standard d D →
    @Whittle.Cut.Singular d C D →
      @Exists.{1} Nat fun (k : Nat) =>
        And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) k)
          (@Exists.{1} (Whittle.Support.Lattice.Roots d k) fun (R : Whittle.Support.Lattice.Roots d k) =>
            And (@Whittle.Support.Lattice.Roots.Valid d k C D R)
              (And
                (∀ (z : Whittle.V k),
                  @Eq.{1} (Whittle.V k)
                    (@Whittle.Support.Lattice.Roots.coordinates d k R (@Whittle.Support.Lattice.Roots.lift d k R z)) z)
                (And
                  (∀ (x : Whittle.V d),
                    Iff
                      (@Membership.mem.{0, 0} (Whittle.V d)
                        (@Submodule.{0, 0} Real (Whittle.V d) Real.semiring
                          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                            (@WithLp.instAddCommGroup.{0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                              (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                fun (i : Whittle.State d) => Real.instAddCommGroup)))
                          (@WithLp.instModule.{0, 0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                    ENNReal.instAddCommMonoidWithOne))
                                PiLp.innerProductSpace._proof_1))
                            Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring
                            (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                              fun (i : Whittle.State d) => Real.instAddCommGroup)
                            (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring
                              (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                              (@Semiring.toModule.{0} Real Real.semiring))))
                        (@SetLike.instMembership.{0, 0}
                          (@Submodule.{0, 0} Real (Whittle.V d) Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                        ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                  fun (i : Whittle.State d) => Real.instAddCommGroup)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                fun (i : Whittle.State d) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                                (@Semiring.toModule.{0} Real Real.semiring))))
                          (Whittle.V d)
                          (@Submodule.setLike.{0, 0} Real (Whittle.V d) Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                        ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                  fun (i : Whittle.State d) => Real.instAddCommGroup)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                fun (i : Whittle.State d) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                                (@Semiring.toModule.{0} Real Real.semiring)))))
                        (@LinearMap.range.{0, 0, 0, 0} Real Real (Whittle.V d) (Whittle.V d) Real.semiring Real.semiring
                          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                            (@WithLp.instAddCommGroup.{0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                              (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                fun (i : Whittle.State d) => Real.instAddCommGroup)))
                          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                            (@WithLp.instAddCommGroup.{0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                              (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                fun (i : Whittle.State d) => Real.instAddCommGroup)))
                          (@WithLp.instModule.{0, 0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                    ENNReal.instAddCommMonoidWithOne))
                                PiLp.innerProductSpace._proof_1))
                            Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring
                            (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                              fun (i : Whittle.State d) => Real.instAddCommGroup)
                            (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring
                              (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                              (@Semiring.toModule.{0} Real Real.semiring)))
                          (@WithLp.instModule.{0, 0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                    ENNReal.instAddCommMonoidWithOne))
                                PiLp.innerProductSpace._proof_1))
                            Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring
                            (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                              fun (i : Whittle.State d) => Real.instAddCommGroup)
                            (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring
                              (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                              (@Semiring.toModule.{0} Real Real.semiring)))
                          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                          (@RingHomSurjective.ids.{0} Real Real.semiring) (@Whittle.linear d (@Whittle.Cut.cov d C D)))
                        x)
                      (@Eq.{1} (Whittle.V d)
                        (@Whittle.Support.Lattice.Roots.lift d k R (@Whittle.Support.Lattice.Roots.coordinates d k R x))
                        x))
                  (And
                    (@Exists.{1} (Whittle.V k → Real) fun (φ : Whittle.V k → Real) =>
                      @Whittle.Support.Lattice.Roots.density d k C D R φ)
                    (∀ (b : Whittle.Budget) (m l : Whittle.Counts d),
                      @Whittle.Feasible d b m l →
                        @Filter.Eventually.{0} (Whittle.V d)
                          (fun (y : Whittle.V d) =>
                            And
                              (@Eq.{1} (Whittle.V d)
                                (@Whittle.Support.Lattice.Roots.lift d k R
                                  (@Whittle.Support.Lattice.Roots.coordinates d k R y))
                                y)
                              (@Membership.mem.{0, 0} (Whittle.V k) (Set.{0} (Whittle.V k))
                                (@Set.instMembership.{0} (Whittle.V k))
                                (@Whittle.Support.Lattice.Roots.nodes d k C D R b m l)
                                (@Whittle.Support.Lattice.Roots.coordinates d k R y)))
                          (@MeasureTheory.ae.{0, 0} (Whittle.V d)
                            (@MeasureTheory.Measure.{0} (Whittle.V d)
                              (@WithLp.measurableSpace.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                        ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                  fun (a : Whittle.State d) => Real.measurableSpace)))
                            (@MeasureTheory.Measure.instFunLike.{0} (Whittle.V d)
                              (@WithLp.measurableSpace.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                        ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                  fun (a : Whittle.State d) => Real.measurableSpace)))
                            (Whittle.Support.Lattice.CoordinatesGoal._proof_1 d)
                            (@Whittle.Support.partLaw d C D b m l Bool.false)))))))

def minus (x u : V d) : Mat d :=
  ∑ i, (x i - u i) • C.baseCov D i

def plus (u : V d) : Mat d :=
  ∑ i, u i • catCov (D.row i (!C.high i))

def firstDensity (R : Roots d k) (φ : V k → ℝ) (x u : V d) (z : V k) : ℝ :=
  let g := φ ∘ R.coordinates
  contract2 (minus C D x u) g (R.lift z) / 2 - contract3 (C.third D) g (R.lift z) / 6

abbrev Coefficients (k : ℕ) := (j : Fin 7) → (Fin j.val → State k) → ℝ

def secondDensity (φ : V k → ℝ) (a : Coefficients k) (z : V k) : ℝ :=
  ∑ j, ∑ w, a j w * iteratedFDeriv ℝ j.val φ z (fun l => e (w l))

def InversionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → C.Rank D →
    ∀ (k : ℕ) (R : Roots d k), R.Valid C D → ∀ φ, R.density C D φ →
    ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 < M ∧ ∀ (b : Budget) m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let Λ := size x u
      let ρ := (partLaw C D b m l false).map R.coordinates
      b.t * Λ ≤ ε → ∃ a : Coefficients k,
        (∀ j w, |a j w| ≤ M * Λ^s) ∧ ∀ z ∈ R.nodes C D b m l,
        |ρ.real {z} / b.t^k - φ z - b.t * firstDensity C D R φ x u z -
          b.t^2 * secondDensity φ a z| ≤ M * b.t^3 * Λ^s

def MidpointGoal : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ f g : ℝ → ℝ,
    (∀ a b, AbsolutelyContinuousOnInterval f a b) → Integrable f →
    (∀ᵐ x, HasDerivAt f (g x) x) → BoundedVariationOn g Set.univ →
    ∀ a t : ℝ, 0 < t → Summable (fun j : ℤ => f (a + t*j)) ∧
      |t * (∑' j : ℤ, f (a + t*j)) - ∫ x, f x| ≤ M * t^2 * (eVariationOn g Set.univ).toReal

def keptTerm (h : V d → ℝ) (x u m : V d) : ℝ :=
  let g := C.projectedSmooth D h
  contract2 (minus C D x u) g m / 2 + contract3 (C.third D) g m / 6

def AddChangesGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
    ∀ R : ℝ, 0 < R → ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 < M ∧
    ∀ (b : Budget), window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let Λ := size x u
      let h := C.bias D ν (b.beta C.q) i
      let g := C.projectedSmooth D h
      let t := b.t
      let y := C.drift D x u
      let ρ := partLaw C D b m l true
      t * Λ ≤ ε →
        C.dotCov D x u = minus C D x u + plus C D u ∧
        (∀ a ∈ tangent d,
          |(∫ z, h (a + z) ∂partLaw C D b m l false) - g a - t * keptTerm C D h x u a| ≤
            M * t^2 * (1 + ‖a‖) * Λ^s) ∧
        (∀ j k l, |∫ z, z j * z k * z l ∂ρ| ≤ M * t^2 * Λ) ∧
        |(∫ z, g (y + z) ∂ρ) - g y - t * contract2 (plus C D u) g y / 2| ≤ M * t^2 * Λ^s ∧
        |(∫ z, keptTerm C D h x u (y + z) ∂ρ) - keptTerm C D h x u y| ≤ M * t * Λ^s

end Support.Lattice

end Whittle

namespace Whittle.Proofs

theorem supportLattice : Whittle.Support.Lattice.CoordinatesGoal ∧
  Whittle.Support.Lattice.InversionGoal ∧
  Whittle.Support.Lattice.MidpointGoal ∧
  Whittle.Support.Lattice.AddChangesGoal := by
  sorry

end Whittle.Proofs
