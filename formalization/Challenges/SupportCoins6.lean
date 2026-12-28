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
def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h
def Bellman (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = max (D.charged ν z.2 i false) (D.charged ν z.2 i true)
def optimalAction (ν : ℝ) (i : State d) (a : Bool) : Prop :=
  ∃ z, D.Bellman ν z ∧ z.1 + z.2 i = D.charged ν z.2 i a
def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}
def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)
def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a
def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)
def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)
end Arm
structure Cut (d : ℕ) where
  q : ℝ
  p : V d
  j : State d
  ell : State d
namespace Cut
variable (C : Cut d) (D : Arm d)
def high (i : State d) : Bool := decide (i ≤ C.j)
def H : V d := vec fun i => bit (C.high i)
def s : V d := vec fun i => 1 - natReal 2 * C.H i
def cost (ν : ℝ) : V d := vec fun i => D.slack ν i (!C.high i)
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
def wIntegrand (ν β : ℝ) (x : V d) : ℝ :=
  C.correction D (C.hW D ν β) x (C.w β x)
def SW (ν β : ℝ) : ℝ := ∫ x, C.wIntegrand D ν β x ∂C.mu D β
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
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Variance
def passive : Mat 4 := Matrix.of ![
  ![20,20,44,16], ![15,2,66,17], ![15,2,66,17], ![40,47,1,12]]
def active : Mat 4 := Matrix.of ![
  ![20,20,44,16], ![20,63,1,16], ![15,2,66,17], ![45,3,41,11]]
def arm : Arm 4 where
  P a := (1/100 : ℝ) • (if a then active else passive)
  r a := if a then ![1, -1/20, -1, -1/20] else 0
def cut : Cut 4 := ⟨1/5, vec ![1/5, 16/125, 64/125, 4/25], 0, 1⟩
def fourth : State 4 := 3
def pB : ℝ := 3/20
def pC : ℝ := 2/5
def d1 : ℝ := 1/20
def sigma : ℝ := Real.sqrt (cut.q * (1-cut.q))
def normal : Measure ℝ := gaussianReal 0 1
def move (β z : ℝ) : ℝ := d1 * max (β - z) 0
def invariant (β : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (μ.prod normal).map (fun x => move β x.1 + sigma * x.2) = μ
def mu (β : ℝ) : Measure ℝ := Classical.epsilon (invariant β)
def Q (β : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ := ∫ g, h (move β z + sigma * g) ∂normal
def excess (β z : ℝ) : ℝ := max (z - β) 0
def series (β z : ℝ) (n : ℕ) : ℝ :=
  (Q β)^[n] (excess β) z - (Q β)^[n] (excess β) 0
def bias (β z : ℝ) : ℝ := ∑' n, series β z n
def H (β m : ℝ) : ℝ := ∫ g, bias β (m + sigma * g) ∂normal
def integrand (β z : ℝ) : ℝ := max (β - z) 0 * deriv (deriv (H β)) (move β z)
def coefficient (β : ℝ) : ℝ := d1 * (pC - pB) * ∫ z, integrand β z ∂mu β
end Variance
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff
namespace Support.Coins
open Variance
theorem _root_.Whittle.Support.Coins.tau._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
def _root_.Whittle.Support.Coins.tau : Real :=
@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
  (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast Whittle.Support.Coins.tau._proof_1))
theorem _root_.Whittle.Support.Coins.VarianceDataGoal._proof_1 : @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0)))
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
def _root_.Whittle.Support.Coins.VarianceDataGoal : Prop :=
And
  (@Eq.{1} (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real)
    (@HPow.hPow.{0, 0, 0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Nat
      (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real)
      (@instHPow.{0, 0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Nat
        (@NPow.toPow.{0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@Monoid.toNPow.{0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@Semiring.toMonoid.{0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@Matrix.semiring.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real.semiring (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))))))
      (@Whittle.Arm.P (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.arm Bool.false) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
    (@DFunLike.coe.{1, 1, 1}
      (Equiv.{1, 1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real))
      (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
      (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real) =>
        Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real)
      (@EquivLike.toFunLike.{1, 1, 1}
        (Equiv.{1, 1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real))
        (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real)
        (@Equiv.instEquivLike.{1, 1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real)))
      (@Matrix.of.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real)
      fun (x j : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @WithLp.ofLp.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
        (@Whittle.Cut.p (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut) j))
  (And
    (∀ (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))),
      @Whittle.simplex (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) m →
        have F : (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) :=
          @Whittle.Arm.fluid (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.arm (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut);
        And
          (@Eq.{1}
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
            (@WithLp.ofLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) (F m)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
            (@HMul.hMul.{0, 0, 0} Real
              ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
              Real (@instHMul.{0} Real Real.instMul) Whittle.Support.Coins.tau
              (@HSub.hSub.{0, 0, 0}
                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
                (@instHSub.{0}
                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
                  Real.instSub)
                (@OfNat.ofNat.{0}
                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
                  (nat_lit 1)
                  (@One.toOfNat1.{0}
                    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))
                    Real.instOne))
                (@WithLp.ofLp.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) (F m)
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0)))))))
          (And
            (@LE.le.{0} Real Real.instLE (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut)
              (@WithLp.ofLp.{0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) (F (F m))
                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0)))))
            (@Eq.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@Nat.iterate.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) F (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) m)
              (@Whittle.Cut.p (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut))))
    (∀ (ν : Real) (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))),
      Iff
        (And (@Whittle.Arm.optimalAction (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.arm ν i Bool.true)
          (@Whittle.Arm.optimalAction (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.arm ν i Bool.false))
        (Or (@Eq.{1} Real ν (@Whittle.Arm.index (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.arm i))
          (And (@Eq.{1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) i Whittle.Variance.fourth) (@Eq.{1} Real ν (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))))
variable {b : Budget}
def eta : V 4 := vec ![cut.q,pB,pB,pC]
theorem _root_.Whittle.Support.Coins.smoothHigh._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 17) (instOfNatNat (nat_lit 17))))
theorem _root_.Whittle.Support.Coins.smoothHigh._proof_2 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 124) (instOfNatNat (nat_lit 124))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 124) (instOfNatNat (nat_lit 124))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 123) (instOfNatNat (nat_lit 123))))
def _root_.Whittle.Support.Coins.smoothHigh : (β m : Real) → Real :=
fun (β m : Real) =>
  @MeasureTheory.integral.{0, 0} Real Real Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup) (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)) Real.measurableSpace
    (ProbabilityTheory.gaussianReal (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@HDiv.hDiv.{0, 0, 0} NNReal NNReal NNReal (@instHDiv.{0} NNReal NNReal.instDiv)
        (@OfNat.ofNat.{0} NNReal (nat_lit 19)
          (@instOfNatAtLeastTwo.{0} NNReal (nat_lit 19)
            (@AddMonoidWithOne.toNatCast.{0} NNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal (@NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal (@Semiring.toNonAssocSemiring.{0} NNReal NNReal.instSemiring))))
            Whittle.Support.Coins.smoothHigh._proof_1))
        (@OfNat.ofNat.{0} NNReal (nat_lit 125)
          (@instOfNatAtLeastTwo.{0} NNReal (nat_lit 125)
            (@AddMonoidWithOne.toNatCast.{0} NNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal (@NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal (@Semiring.toNonAssocSemiring.{0} NNReal NNReal.instSemiring))))
            Whittle.Support.Coins.smoothHigh._proof_2))))
    fun (z : Real) => Whittle.Variance.bias β (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) m z)
def _root_.Whittle.Support.Coins.raiseC : (β : Real) → (x : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) :=
fun (β : Real) (x : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
  @Whittle.vec (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
    (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
      (@Max.max.{0} Real Real.instMax
        (@HSub.hSub.{0, 0, 0}
          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
          Real
          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
          (@instHSub.{0}
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
            Real.instSub)
          (@WithLp.ofLp.{0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
            ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) x
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
          β)
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
        (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@Max.max.{0} Real Real.instMax
              (@HSub.hSub.{0, 0, 0} Real
                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                Real (@instHSub.{0} Real Real.instSub) β
                (@WithLp.ofLp.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) x
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0)))))
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
            (@Matrix.vecEmpty.{0} Real)))))
theorem _root_.Whittle.Support.Coins.ExchangeGoal._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))))
theorem _root_.Whittle.Support.Coins.ExchangeGoal._proof_2 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))
def _root_.Whittle.Support.Coins.ExchangeGoal : Prop :=
And
  (@Eq.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (@HSub.hSub.{0, 0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (@instHSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@SubNegMonoid.toSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@AddGroup.toSubNegMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@AddCommGroup.toAddGroup.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@WithLp.instAddCommGroup.{0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))))
      (@Whittle.Cut.change (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 1))))
      (@Whittle.Cut.change (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3)))))
    (@HSMul.hSMul.{0, 0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (@instHSMul.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@WithLp.instSMul.{0, 0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
          (@Function.hasSMul.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real (@instSMulOfMul.{0} Real Real.instMul))))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 21) (@instOfNatAtLeastTwo.{0} Real (nat_lit 21) Real.instNatCast Whittle.Support.Coins.ExchangeGoal._proof_1))
        (@OfNat.ofNat.{0} Real (nat_lit 20) (@instOfNatAtLeastTwo.{0} Real (nat_lit 20) Real.instNatCast Whittle.Support.Coins.ExchangeGoal._proof_2)))
      (@HSub.hSub.{0, 0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@instHSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@SubNegMonoid.toSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@AddGroup.toSubNegMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@AddCommGroup.toAddGroup.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (@WithLp.instAddCommGroup.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                  (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))))
        (@Whittle.e (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 1))))
        (@Whittle.e (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 2)))))))
  (And
    (@Eq.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (@DFunLike.coe.{1, 1, 1}
        (@LinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@WithLp.instAddCommGroup.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@WithLp.instAddCommGroup.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (@WithLp.instModule.{0, 0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
            Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
            (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
              (@Semiring.toModule.{0} Real Real.semiring)))
          (@WithLp.instModule.{0, 0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
            Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
            (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
              (@Semiring.toModule.{0} Real Real.semiring))))
        (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@LinearMap.instFunLike.{0, 0, 0, 0} Real Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real.semiring Real.semiring
          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@WithLp.instAddCommGroup.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@WithLp.instAddCommGroup.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (@WithLp.instModule.{0, 0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
            Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
            (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
              (@Semiring.toModule.{0} Real Real.semiring)))
          (@WithLp.instModule.{0, 0}
            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
            Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
            (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
              (@Semiring.toModule.{0} Real Real.semiring)))
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))
        (@Whittle.Cut.A (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm)
        (@HSub.hSub.{0, 0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@instHSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@SubNegMonoid.toSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@AddGroup.toSubNegMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (@AddCommGroup.toAddGroup.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (@WithLp.instAddCommGroup.{0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                    ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                    (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))))
          (@Whittle.Cut.change (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 1))))
          (@Whittle.Cut.change (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))))
      (@OfNat.ofNat.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
        (@Zero.toOfNat0.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@NegZeroClass.toZero.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (@SubNegZeroMonoid.toNegZeroClass.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@SubtractionMonoid.toSubNegZeroMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (@SubtractionCommMonoid.toSubtractionMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (@AddCommGroup.toDivisionAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (@WithLp.instAddCommGroup.{0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                      (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))))))))
    (∀ (ν : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Ioo.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) ν →
        ∀ (β : Real),
          And
            (@Eq.{1} Real (@Whittle.Cut.JW (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β)
              (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                (@MeasureTheory.integral.{0, 0} Real Real Real.normedAddCommGroup
                  (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup) (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                  Real.measurableSpace (Whittle.Variance.mu β) fun (z : Real) => Whittle.Variance.excess β z)
                (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ν β)))
            (And
              (@Eq.{1} Real (@Whittle.Cut.JW (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β)
                (@Whittle.Cut.JOpt (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β))
              (And
                (@Eq.{1} Real
                  (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@Whittle.Cut.SW (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β)
                    (@Whittle.Cut.SOpt (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β))
                  (Whittle.Variance.coefficient β))
                (And (@Whittle.Cut.LinearSelects (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β (Whittle.Support.Coins.raiseC β))
                  (∀ (x : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))),
                    @Membership.mem.{0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (@Submodule.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real.semiring
                          (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (@WithLp.instAddCommGroup.{0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                          (@WithLp.instModule.{0, 0}
                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                            Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                            (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                            (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                              (@Semiring.toModule.{0} Real Real.semiring))))
                        (@SetLike.instMembership.{0, 0}
                          (@Submodule.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring))))
                          (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (@Submodule.setLike.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring)))))
                        (Whittle.tangent (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) x →
                      have y : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) :=
                        @DFunLike.coe.{1, 1, 1}
                          (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                            (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (@PiLp.topologicalSpace.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                            (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (@PiLp.topologicalSpace.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring))))
                          (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (x : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real Real.semiring Real.semiring (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                            (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (@PiLp.topologicalSpace.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                            (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (@PiLp.topologicalSpace.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                              fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring)))
                            (@WithLp.instModule.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              Real ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.semiring
                              (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
                              (@Pi.Function.module.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real Real.semiring
                                (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)) (@Semiring.toModule.{0} Real Real.semiring))))
                          (@Whittle.Cut.proj (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm) x;
                      And
                        (∀ (u : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))),
                          Iff
                            (@Membership.mem.{0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Set.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                              (@Set.instMembership.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                              (@Whittle.Cut.minimizers (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β x) u)
                            (And
                              (@Membership.mem.{0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Set.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                                (@Set.instMembership.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                                (@Whittle.Cut.actions (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut β x) u)
                              (And
                                (@Eq.{1}
                                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                                  (@WithLp.ofLp.{0}
                                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                        PiLp.innerProductSpace._proof_1))
                                    ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) u
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                                  (Whittle.Variance.excess β
                                    (@WithLp.ofLp.{0}
                                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                          PiLp.innerProductSpace._proof_1))
                                      ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) x
                                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))))
                                (@Eq.{1}
                                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 2))))
                                  (@WithLp.ofLp.{0}
                                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                        PiLp.innerProductSpace._proof_1))
                                    ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) u
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 2))))
                                  (@OfNat.ofNat.{0}
                                    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
                                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 2))))
                                    (nat_lit 0)
                                    (@Zero.toOfNat0.{0}
                                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
                                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 2))))
                                      Real.instZero))))))
                        (@Eq.{1} Real
                          (@Whittle.Cut.d0 (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm ν β Whittle.Branch.optimum y
                            (@HSub.hSub.{0, 0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (@instHSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                                (@SubNegMonoid.toSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                                  (@AddGroup.toSubNegMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                                    (@AddCommGroup.toAddGroup.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                                      (@WithLp.instAddCommGroup.{0}
                                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                            PiLp.innerProductSpace._proof_1))
                                        ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                                        (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                                          fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))))
                              (@Whittle.e (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 1))))
                              (@Whittle.e (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)
                                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 3))))))
                          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) Whittle.Variance.d1 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) Whittle.Variance.pC Whittle.Variance.pB))
                            (@deriv.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real Real.instAddCommGroup
                              (@Semiring.toModule.{0} Real
                                (@CommSemiring.toSemiring.{0} Real
                                  (@Semifield.toCommSemiring.{0} Real
                                    (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                              (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@deriv.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real Real.instAddCommGroup
                                (@Semiring.toModule.{0} Real
                                  (@CommSemiring.toSemiring.{0} Real
                                    (@Semifield.toCommSemiring.{0} Real
                                      (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                                (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (Whittle.Support.Coins.smoothHigh β))
                              (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Whittle.dot (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.eta x)
                                (Whittle.Variance.move β
                                  (@WithLp.ofLp.{0}
                                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                        PiLp.innerProductSpace._proof_1))
                                    ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) x
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0)))))))))))))))
end Support.Coins
end Whittle
namespace Whittle.Proofs
theorem supportCoins6 : Whittle.Support.Coins.ExchangeGoal := by
  sorry
end Whittle.Proofs
