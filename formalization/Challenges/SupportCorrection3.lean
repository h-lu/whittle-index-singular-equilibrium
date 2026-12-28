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

namespace Whittle.Family

end Whittle.Family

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

def minimizers (ν β : ℝ) (x : V d) : Set (V d) :=
  {u ∈ C.actions β x | C.residual D ν β x u = 0}

def Selects (ν β : ℝ) (σ : Selector d) : Prop :=
  Measurable σ ∧ ∀ x ∈ tangent d, σ x ∈ C.minimizers D ν β x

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

def correction (h : V d → ℝ) (x u : V d) : ℝ :=
  let H := C.projectedSmooth D h
  let m := C.drift D x u
  contract2 (C.dotCov D x u) H m / natReal 2 + contract3 (C.third D) H m / natReal 6

def wSeries (ν β : ℝ) (x : V d) (n : ℕ) : ℝ :=
  (C.Q D β)^[n] (C.wCost D ν β) x - C.JW D ν β

def hW (ν β : ℝ) (x : V d) : ℝ := ∑' n, C.wSeries D ν β x n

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

end Cut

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

def face (ν β : ℝ) (i : Branch) (y : V d) : Set (V d) :=
  match i with
  | .priority => {C.w β y}
  | .optimum => C.minimizers D ν β y

def projectedMean (ν β : ℝ) (i : Branch) (y : V d) : V d :=
  C.proj D (C.drift D y (Classical.epsilon (fun u => u ∈ C.face D ν β i y)))

def nextY (ν β : ℝ) (i : Branch) (y z : V d) : V d :=
  C.projectedMean D ν β i y + C.proj D z

def Ykernel (ν β : ℝ) (i : Branch) (g : V d → ℝ) (y : V d) : ℝ :=
  ∫ z, g (C.nextY D ν β i y z) ∂C.noise D

def YInvariant (ν β : ℝ) (i : Branch) (π : Measure (V d)) : Prop :=
  IsProbabilityMeasure π ∧ carriedBy (C.visible D) π ∧
  (π.prod (C.noise D)).map (fun z => C.nextY D ν β i z.1 z.2) = π

def stateRow (ν β : ℝ) (i : Branch) (y x : V d) : ℝ :=
  contract2 (∑ k, x k • C.baseCov D k) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 2

def actionRow (ν β : ℝ) (i : Branch) (y u : V d) : ℝ :=
  contract2 (∑ k, u k • C.deltaCov D k) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 2

def center (x : V d) : V d := x - mass x • C.p

def rowSeries (ν β : ℝ) (i : Branch) (y x : V d) (n : ℕ) : ℝ :=
  (C.Ykernel D ν β i)^[n] (fun z => C.stateRow D ν β i z ((C.A D ^ n) (C.center x))) y

def B0 (ν β : ℝ) (i : Branch) (y x : V d) : ℝ := ∑' n, C.rowSeries D ν β i y x n

def d0 (ν β : ℝ) (i : Branch) (y u : V d) : ℝ :=
  C.actionRow D ν β i y u +
    C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.B D u)) y

def linearValues (ν β : ℝ) (i : Branch) (y : V d) : Set ℝ :=
  C.d0 D ν β i y '' C.face D ν β i y

def LinearSelects (ν β : ℝ) (σ : Selector d) : Prop :=
  C.Selects D ν β σ ∧ ∀ x ∈ tangent d,
    let y := C.proj D x
    σ y = σ x ∧ IsLeast (C.linearValues D ν β .optimum y) (C.d0 D ν β .optimum y (σ x))

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

theorem _root_.Whittle.Support.projectedLaw._proof_1 : ∀ {d : Nat},
  Nonempty.{1}
    (@MeasureTheory.Measure.{0} (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → Real) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))) :=
fun {d : Nat} =>
  @instNonemptyOfInhabited.{1}
    (@MeasureTheory.Measure.{0} (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))
    (@MeasureTheory.Measure.instInhabited.{0} (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))

def _root_.Whittle.Support.projectedLaw : {d : Nat} →
  (C : Whittle.Cut d) →
    (D : Whittle.Arm d) →
      (ν β : Real) →
        (i : Whittle.Branch) →
          @MeasureTheory.Measure.{0} (Whittle.V d)
            (@WithLp.measurableSpace.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)) :=
fun {d : Nat} (C : Whittle.Cut d) (D : Whittle.Arm d) (ν β : Real) (i : Whittle.Branch) =>
  @Classical.epsilon.{1}
    (@MeasureTheory.Measure.{0} (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))
    (@Whittle.Support.projectedLaw._proof_1 d) (@Whittle.Cut.YInvariant d C D ν β i)

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

abbrev _root_.Whittle.Support.BranchData.match_1.{u_1} : (motive : Whittle.Branch → Sort u_1) → (i : Whittle.Branch) → (h_1 : (_ : Unit) → motive Whittle.Branch.priority) → (h_2 : (_ : Unit) → motive Whittle.Branch.optimum) → motive i :=
fun (motive : Whittle.Branch → Sort u_1) (i : Whittle.Branch) (h_1 : (_ : Unit) → motive Whittle.Branch.priority) (h_2 : (_ : Unit) → motive Whittle.Branch.optimum) =>
  @Whittle.Branch.casesOn.{u_1} (fun (x : Whittle.Branch) => motive x) i (h_1 Unit.unit) (h_2 Unit.unit)

def _root_.Whittle.Support.BranchData : {d : Nat} → (C : Whittle.Cut d) → (D : Whittle.Arm d) → (ν : Real) → (i : Whittle.Branch) → Prop :=
fun {d : Nat} (C : Whittle.Cut d) (D : Whittle.Arm d) (ν : Real) (i : Whittle.Branch) =>
  And (@Whittle.Arm.Standard d D)
    (And (@Whittle.Cut.Singular d C D)
      (And (@Whittle.Cut.Rank d C D)
        (Whittle.Support.BranchData.match_1.{1} (fun (i : Whittle.Branch) => Prop) i
          (fun (_ : Unit) => And (@Whittle.Arm.Uniform d D (@Whittle.Cut.q d C) (@Whittle.Cut.p d C)) (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Whittle.Cut.prices d C D) ν)) fun (_ : Unit) =>
          @Whittle.Cut.Strict d C D ν)))

theorem _root_.Whittle.Support.LiftingGoal._proof_1 : ∀ (d : Nat),
  @MeasureTheory.OuterMeasureClass.{0, 0}
    (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
      (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
        (@WithLp.measurableSpace.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          ((i : Whittle.State d) → Real) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
        (@WithLp.measurableSpace.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          ((i : Whittle.State d) → Real) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))))
    (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
    (@MeasureTheory.Measure.instFunLike.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
      (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
        (@WithLp.measurableSpace.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          ((i : Whittle.State d) → Real) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
        (@WithLp.measurableSpace.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          ((i : Whittle.State d) → Real) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))) :=
fun (d : Nat) =>
  @MeasureTheory.Measure.instOuterMeasureClass.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
    (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
      (@WithLp.measurableSpace.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))

def _root_.Whittle.Support.LiftingGoal : Prop :=
∀ (d : Nat) (D : Whittle.Arm d) (C : Whittle.Cut d) (ν : Real),
  @Whittle.Support.BranchData d C D ν Whittle.Branch.optimum →
    ∀ (β : Real),
      And
        (∀
          (ρ :
            @MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
              (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                (@WithLp.measurableSpace.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                (@WithLp.measurableSpace.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))),
          @Membership.mem.{0, 0}
              (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                  (@WithLp.measurableSpace.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                  (@WithLp.measurableSpace.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))))
              (Set.{0}
                (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                  (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                    (@WithLp.measurableSpace.{0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                    (@WithLp.measurableSpace.{0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))))
              (@Set.instMembership.{0}
                (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                  (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                    (@WithLp.measurableSpace.{0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                    (@WithLp.measurableSpace.{0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))))
              (@Whittle.Cut.occupations d C D ν β) ρ →
            @Eq.{1}
              (@MeasureTheory.Measure.{0} (Whittle.V d)
                (@WithLp.measurableSpace.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))
              (@MeasureTheory.Measure.map.{0, 0} (Whittle.V d) (Whittle.V d)
                (@WithLp.measurableSpace.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                (@WithLp.measurableSpace.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                (@DFunLike.coe.{1, 1, 1}
                  (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (Whittle.V d)
                    (@PiLp.topologicalSpace.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                      (@WithLp.instAddCommGroup.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)))
                    (Whittle.V d)
                    (@PiLp.topologicalSpace.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                      (@WithLp.instAddCommGroup.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)))
                    (@WithLp.instModule.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)
                      (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring)))
                    (@WithLp.instModule.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)
                      (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring))))
                  (Whittle.V d) (fun (x : Whittle.V d) => Whittle.V d)
                  (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real Real.semiring Real.semiring (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (Whittle.V d)
                    (@PiLp.topologicalSpace.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                      (@WithLp.instAddCommGroup.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)))
                    (Whittle.V d)
                    (@PiLp.topologicalSpace.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                      (@WithLp.instAddCommGroup.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)))
                    (@WithLp.instModule.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)
                      (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring)))
                    (@WithLp.instModule.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) => Real.instAddCommGroup)
                      (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring))))
                  (@Whittle.Cut.proj d C D))
                (@MeasureTheory.Measure.fst.{0, 0} (Whittle.V d) (Whittle.V d)
                  (@WithLp.measurableSpace.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                  (@WithLp.measurableSpace.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                  ρ))
              (@Whittle.Support.projectedLaw d C D ν β Whittle.Branch.optimum))
        (∀ (σ : Whittle.Selector d),
          @Whittle.Cut.LinearSelects d C D ν β σ →
            @Exists.{1}
              (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                  (@WithLp.measurableSpace.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                  (@WithLp.measurableSpace.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))))
              fun
                (ρ :
                  @MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                    (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                      (@WithLp.measurableSpace.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                      (@WithLp.measurableSpace.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))) =>
              And
                (@Membership.mem.{0, 0}
                  (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                    (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                      (@WithLp.measurableSpace.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                      (@WithLp.measurableSpace.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))))
                  (Set.{0}
                    (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                      (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                        (@WithLp.measurableSpace.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                        (@WithLp.measurableSpace.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))))
                  (@Set.instMembership.{0}
                    (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                      (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                        (@WithLp.measurableSpace.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                        (@WithLp.measurableSpace.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))))
                  (@Whittle.Cut.occupations d C D ν β) ρ)
                (And
                  (@Filter.Eventually.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                    (fun (z : Prod.{0, 0} (Whittle.V d) (Whittle.V d)) => @Eq.{1} (Whittle.V d) (@Prod.snd.{0, 0} (Whittle.V d) (Whittle.V d) z) (σ (@Prod.fst.{0, 0} (Whittle.V d) (Whittle.V d) z)))
                    (@MeasureTheory.ae.{0, 0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                      (@MeasureTheory.Measure.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                        (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                          (@WithLp.measurableSpace.{0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                            ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                          (@WithLp.measurableSpace.{0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                            ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))))
                      (@MeasureTheory.Measure.instFunLike.{0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d))
                        (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                          (@WithLp.measurableSpace.{0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                            ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                          (@WithLp.measurableSpace.{0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                            ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))))
                      (Whittle.Support.LiftingGoal._proof_1 d) ρ))
                  (@Eq.{1} Real (@Whittle.Cut.SOpt d C D ν β)
                    (@MeasureTheory.integral.{0, 0} (Prod.{0, 0} (Whittle.V d) (Whittle.V d)) Real Real.normedAddCommGroup
                      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup) (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                      (@Prod.instMeasurableSpace.{0, 0} (Whittle.V d) (Whittle.V d)
                        (@WithLp.measurableSpace.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace))
                        (@WithLp.measurableSpace.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) => Real.measurableSpace)))
                      ρ fun (z : Prod.{0, 0} (Whittle.V d) (Whittle.V d)) => @Whittle.Cut.optIntegrand d C D ν β z))))

end Support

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

theorem supportCorrection3 : Whittle.Support.LiftingGoal := by
  sorry

end Whittle.Proofs
