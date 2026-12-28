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

abbrev CountLaw (d : ℕ) := PMF (Counts d)

variable {d : ℕ} {b : Budget}

def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N

def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N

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

def Invariant (b : Budget) (rank : State d → ℕ) (π : CountLaw d) : Prop :=
  (∀ m ∈ π.support, ValidCounts b m) ∧
  ∀ m', (π m').toReal = ∑' m, (π m).toReal * D.countStep m (byRank b rank m) m'

def StationaryW (b : Budget) (π : CountLaw d) : Prop := D.Invariant b Fin.val π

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

def leadW (ν β : ℝ) : ℝ := C.JW D ν β - C.k D ν β

end Cut

def LawLimit (laws : ℕ → Measure (V d)) (μ : Measure (V d)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ n, IsProbabilityMeasure (laws n)) ∧
  (∀ g : V d → ℝ, Continuous g → (∃ L : ℝ, ∀ x, |g x| ≤ L) →
    Tendsto (fun n => ∫ x, g x ∂laws n) atTop (𝓝 (∫ x, g x ∂μ))) ∧
  ∀ r : ℝ, 0 < r →
    Integrable (fun x => ‖x‖ ^ r) μ ∧ (∀ n, Integrable (fun x => ‖x‖ ^ r) (laws n)) ∧
    Tendsto (fun n => ∫ x, ‖x‖ ^ r ∂laws n) atTop (𝓝 (∫ x, ‖x‖ ^ r ∂μ))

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

def scaledLaw (b : Budget) (π : CountLaw d) : Measure (V d) := π.toMeasure.map (C.X b)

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

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

namespace Cut

variable (C : Cut d) (D : Arm d)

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

def centeredCov (ρ : Measure (V d)) (S : Mat d) : Prop :=
  IsProbabilityMeasure ρ ∧ carriedBy (tangent d) ρ ∧ Integrable (fun z => ‖z‖^2) ρ ∧
    (∫ z, z ∂ρ) = 0 ∧ ∀ i j, (∫ z, z i * z j ∂ρ) = S i j

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def SquareTail (μ : Measure (V d)) (c M : ℝ) : Prop :=
  Integrable (fun x => Real.exp (c * ‖x‖^2)) μ ∧ (∫ x, Real.exp (c * ‖x‖^2) ∂μ) ≤ M

def QuotientGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  (∀ x, x ∈ tangent d ↔ mass x = 0) ∧
  (∀ z, z ∈ C.invisible D ↔ z ∈ tangent d ∧ ∀ n : ℕ, dot C.H ((C.A D ^ n) z) = 0) ∧
  (∀ z ∈ C.invisible D, C.A D z ∈ C.invisible D) ∧
  (∀ x ∈ tangent d, C.proj D x ∈ C.visible D ∧ x - C.proj D x ∈ C.invisible D ∧
    ∀ β, C.actions β x = C.actions β (C.proj D x) ∧ C.w β x = C.w β (C.proj D x) ∧
      ∀ u, C.proj D (C.drift D x u) = C.proj D (C.drift D (C.proj D x) u)) ∧
  (C.Rank D ↔ ∀ x ∈ C.visible D, x ≠ 0 → 0 < dot x (linear (C.cov D) x)) ∧
  ((∀ a i j, 0 < D.P a i j) → C.Rank D)

def GramianGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  let P := D.transition C.high
  let sigma := catCov C.p
  let S := LinearMap.range (linear (C.cov D))
  (C.cov D).PosSemidef ∧ IsGaussian (C.noise D) ∧ centeredCov (C.noise D) (C.cov D) ∧
    carriedBy S (C.noise D) ∧
    (∀ z ∈ S, ∀ r : ℝ, 0 < r → 0 < C.noise D (Metric.ball z r)) ∧
    C.cov D = sigma - P.transpose * sigma * P ∧
    HasSum (fun n : ℕ => P.transpose ^ n * C.cov D * P^n) sigma ∧
    dot C.H (linear sigma C.H) = C.q * (1 - C.q) ∧
    ∃ n : ℕ, IsLeast {k : ℕ | ∃ z ∈ S, dot C.H ((C.A D ^ k) z) ≠ 0} n

def evolveW (β : ℝ) (μ : Measure (V d)) : Measure (V d) :=
  (μ.prod (C.noise D)).map (fun z => C.f D β z.1 + z.2)

abbrev Chain (d : ℕ) := ℕ → V d

def stateHistory (n : ℕ) (ω : Chain d) : Fin (n+1) → V d := fun k => ω k.val

def WProcess (β : ℝ) (μ : Measure (V d)) (ρ : Measure (Chain d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.map (fun ω => ω 0) = μ ∧ ∀ n,
    (∀ᵐ ω ∂ρ, ω n ∈ tangent d) ∧
    ρ.map (fun ω => (stateHistory n ω, ω (n+1) - C.f D β (ω n))) =
      (ρ.map (stateHistory n)).prod (C.noise D)

def GaussianPathGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
    ∀ β μ, IsProbabilityMeasure μ → carriedBy (tangent d) μ →
      (∃! ρ, WProcess C D β μ ρ) ∧ ∀ ρ, WProcess C D β μ ρ →
        (∀ n, ρ.map (fun ω => ω n) = (evolveW C D β)^[n] μ) ∧
        (C.WInvariant D β μ ↔ ∀ n, ρ.map (fun ω => ω n) = μ)

theorem _root_.Whittle.Support.CommonComponentGoal._proof_1 : Nat.AtLeastTwo
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

theorem _root_.Whittle.Support.CommonComponentGoal._proof_2 : ∀ (d : Nat),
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

def _root_.Whittle.Support.CommonComponentGoal : Prop :=
∀ (d : Nat) (D : Whittle.Arm d) (C : Whittle.Cut d),
  @Whittle.Arm.Standard d D →
    @Whittle.Cut.Singular d C D →
      @Whittle.Arm.Uniform d D (@Whittle.Cut.q d C) (@Whittle.Cut.p d C) →
        And
          (@Exists.{1} Nat fun (h : Nat) =>
            And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) h)
              (∀ (x : Whittle.V d),
                @Membership.mem.{0, 0} (Whittle.V d)
                    (@Submodule.{0, 0} Real (Whittle.V d) Real.semiring
                      (@AddCommGroup.toAddCommMonoid.{0} (Whittle.V d)
                        (@WithLp.instAddCommGroup.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                              (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                              PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                          (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                            fun (i : Whittle.State d) => Real.instAddCommGroup)))
                      (@WithLp.instModule.{0, 0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                            (@AddMonoidWithOne.toNatCast.{0} ENNReal
                              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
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
                                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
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
                                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                              PiLp.innerProductSpace._proof_1))
                          Real ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i) Real.semiring
                          (@Pi.addCommGroup.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                            fun (i : Whittle.State d) => Real.instAddCommGroup)
                          (@Pi.Function.module.{0, 0, 0} (Whittle.State d) Real Real Real.semiring
                            (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
                            (@Semiring.toModule.{0} Real Real.semiring)))))
                    (Whittle.tangent d) x →
                  @LE.le.{0} Real Real.instLE
                    (@Norm.norm.{0} (Whittle.V d)
                      (@PiLp.instNorm.{0, 0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                            (@AddMonoidWithOne.toNatCast.{0} ENNReal
                              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                            PiLp.innerProductSpace._proof_1))
                        (Whittle.State d) (fun (x : Whittle.State d) => Real) (Fin.fintype d)
                        fun (i : Whittle.State d) => Real.norm)
                      (@Nat.iterate.{1} (Whittle.V d)
                        (@Whittle.Cut.f d C D
                          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
                        h x))
                    (@HDiv.hDiv.{0, 0, 0} Real Real Real
                      (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                      (@Norm.norm.{0} (Whittle.V d)
                        (@PiLp.instNorm.{0, 0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                              (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                              PiLp.innerProductSpace._proof_1))
                          (Whittle.State d) (fun (x : Whittle.State d) => Real) (Fin.fintype d)
                          fun (i : Whittle.State d) => Real.norm)
                        x)
                      (@OfNat.ofNat.{0} Real (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                          Whittle.Support.CommonComponentGoal._proof_1)))))
          (∀ (β : Real),
            @Exists.{1} (Set.{0} (Whittle.V d)) fun (T : Set.{0} (Whittle.V d)) =>
              And
                (@IsClosed.{0} (Whittle.V d)
                  (@PiLp.topologicalSpace.{0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) =>
                    @UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  T)
                (And (@Set.Nonempty.{0} (Whittle.V d) T)
                  (And
                    (@LE.le.{0} (Set.{0} (Whittle.V d)) (@Set.instLE.{0} (Whittle.V d)) T
                      (@SetLike.coe.{0, 0}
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
                              (@Semiring.toModule.{0} Real Real.semiring))))
                        (Whittle.tangent d)))
                    (And
                      (∀
                        (μ :
                          @MeasureTheory.Measure.{0} (Whittle.V d)
                            (@WithLp.measurableSpace.{0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                              (@MeasurableSpace.pi.{0, 0} (Whittle.State d) (fun (x : Whittle.State d) => Real)
                                fun (a : Whittle.State d) => Real.measurableSpace))),
                        @Whittle.Cut.WInvariant d C D β μ →
                          @Filter.Eventually.{0} (Whittle.V d)
                            (fun (x : Whittle.V d) =>
                              @Membership.mem.{0, 0} (Whittle.V d) (Set.{0} (Whittle.V d))
                                (@Set.instMembership.{0} (Whittle.V d)) T x)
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
                              (Whittle.Support.CommonComponentGoal._proof_2 d) μ))
                      (∀ (K : Set.{0} (Whittle.V d)),
                        @IsCompact.{0} (Whittle.V d)
                            (@PiLp.topologicalSpace.{0, 0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                      ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              (Whittle.State d) (fun (x : Whittle.State d) => Real) fun (i : Whittle.State d) =>
                              @UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            K →
                          @LE.le.{0} (Set.{0} (Whittle.V d)) (@Set.instLE.{0} (Whittle.V d)) K T →
                            @Exists.{1} Nat fun (n : Nat) =>
                              @Exists.{1}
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
                                fun
                                  (η :
                                    @MeasureTheory.Measure.{0} (Whittle.V d)
                                      (@WithLp.measurableSpace.{0}
                                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                            (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                ENNReal.instAddCommMonoidWithOne))
                                            PiLp.innerProductSpace._proof_1))
                                        ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                        (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                          (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                          Real.measurableSpace))) =>
                                And
                                  (@LT.lt.{0} Nat instLTNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) n)
                                  (And
                                    (@LT.lt.{0} ENNReal
                                      (@Preorder.toLT.{0} ENNReal
                                        (@PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder))
                                      (@OfNat.ofNat.{0} ENNReal (nat_lit 0)
                                        (@Zero.toOfNat0.{0} ENNReal ENNReal.instZero))
                                      (@DFunLike.coe.{1, 1, 1}
                                        (@MeasureTheory.Measure.{0} (Whittle.V d)
                                          (@WithLp.measurableSpace.{0}
                                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                    ENNReal.instAddCommMonoidWithOne))
                                                PiLp.innerProductSpace._proof_1))
                                            ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                            (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                              (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                              Real.measurableSpace)))
                                        (Set.{0} (Whittle.V d)) (fun (x : Set.{0} (Whittle.V d)) => ENNReal)
                                        (@MeasureTheory.Measure.instFunLike.{0} (Whittle.V d)
                                          (@WithLp.measurableSpace.{0}
                                            (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                              (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                  (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                    ENNReal.instAddCommMonoidWithOne))
                                                PiLp.innerProductSpace._proof_1))
                                            ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                            (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                              (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                              Real.measurableSpace)))
                                        η (@Set.univ.{0} (Whittle.V d))))
                                    (∀ (x : Whittle.V d),
                                      @Membership.mem.{0, 0} (Whittle.V d) (Set.{0} (Whittle.V d))
                                          (@Set.instMembership.{0} (Whittle.V d)) K x →
                                        @LE.le.{0}
                                          (@MeasureTheory.Measure.{0} (Whittle.V d)
                                            (@WithLp.measurableSpace.{0}
                                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                  (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                    (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                      ENNReal.instAddCommMonoidWithOne))
                                                  PiLp.innerProductSpace._proof_1))
                                              ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                              (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                                (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                                Real.measurableSpace)))
                                          (@Preorder.toLE.{0}
                                            (@MeasureTheory.Measure.{0} (Whittle.V d)
                                              (@WithLp.measurableSpace.{0}
                                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                        ENNReal.instAddCommMonoidWithOne))
                                                    PiLp.innerProductSpace._proof_1))
                                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                                (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                                  (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                                  Real.measurableSpace)))
                                            (@PartialOrder.toPreorder.{0}
                                              (@MeasureTheory.Measure.{0} (Whittle.V d)
                                                (@WithLp.measurableSpace.{0}
                                                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                          ENNReal.instAddCommMonoidWithOne))
                                                      PiLp.innerProductSpace._proof_1))
                                                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                                  (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                                    (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                                    Real.measurableSpace)))
                                              (@MeasureTheory.Measure.instPartialOrder.{0} (Whittle.V d)
                                                (@WithLp.measurableSpace.{0}
                                                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                          ENNReal.instAddCommMonoidWithOne))
                                                      PiLp.innerProductSpace._proof_1))
                                                  ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                                  (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                                    (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                                    Real.measurableSpace)))))
                                          η
                                          (@Nat.iterate.{1}
                                            (@MeasureTheory.Measure.{0} (Whittle.V d)
                                              (@WithLp.measurableSpace.{0}
                                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                        ENNReal.instAddCommMonoidWithOne))
                                                    PiLp.innerProductSpace._proof_1))
                                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                                (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                                  (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                                  Real.measurableSpace)))
                                            (@Whittle.Support.evolveW d C D β) n
                                            (@MeasureTheory.Measure.dirac.{0} (Whittle.V d)
                                              (@WithLp.measurableSpace.{0}
                                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                                                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                                                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal
                                                        ENNReal.instAddCommMonoidWithOne))
                                                    PiLp.innerProductSpace._proof_1))
                                                ((i : Whittle.State d) → (fun (x : Whittle.State d) => Real) i)
                                                (@MeasurableSpace.pi.{0, 0} (Whittle.State d)
                                                  (fun (x : Whittle.State d) => Real) fun (a : Whittle.State d) =>
                                                  Real.measurableSpace))
                                              x)))))))))

def Lemma_4_2 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    (∀ β, (∃! μ, C.WInvariant D β μ) ∧ C.WInvariant D β (C.mu D β) ∧
      0 < C.mu D β {x | β < dot C.H x} ∧ 0 < C.mu D β {x | dot C.H x < β}) ∧
    ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
      ∀ β : ℝ, |β| ≤ R → SquareTail (C.mu D β) c M

def LawContinuityGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    (∀ (z : ℕ → ℝ) β, Tendsto z atTop (𝓝 β) → LawLimit (C.mu D ∘ z) (C.mu D β)) ∧
    ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
      ∀ b : Budget, window C.q R b → ∀ π, D.StationaryW b π →
        SquareTail (C.scaledLaw b π) c M ∧
        π.toMeasure.real {m | C.U b m (wCounts b m) ≠ C.w (b.beta C.q) (C.X b m)} ≤
          M * Real.exp (-c * b.N)

def Lemma_4_4 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
  C.Rank D → ∀ ν ∈ C.prices D,
    Continuous (fun z : ℝ × V d => C.hW D ν z.1 (C.proj D z.2)) ∧
    (∀ β, ∀ x ∈ tangent d, Summable (C.wSeries D ν β x) ∧
      C.hW D ν β x = C.hW D ν β (C.proj D x) ∧
      Integrable (fun z => C.hW D ν β (C.f D β x + z)) (C.noise D) ∧
      C.hW D ν β x - C.Q D β (C.hW D ν β) x = C.wCost D ν β x - C.JW D ν β) ∧
    ∀ R : ℝ, 0 < R → ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ r < 1 ∧
      ∀ β : ℝ, |β| ≤ R → ∀ x ∈ tangent d,
        (∀ n : ℕ, |C.wSeries D ν β x n| ≤ M * r^n * (1 + ‖x‖)) ∧
        |C.hW D ν β x| ≤ M * (1 + ‖x‖) ∧ ∀ y ∈ tangent d,
          |C.hW D ν β x - C.hW D ν β y| ≤ M * (1 + ‖x‖ + ‖y‖) * ‖x-y‖

def PriceIndependenceGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    ∀ ν ∈ C.prices D, ∀ ξ ∈ C.prices D, C.leadW D ν = C.leadW D ξ ∧
    ∀ β, (0 ≤ β → C.leadW D ν β = slope C D C.j * (D.index C.j - D.index C.ell) *
        ∫ x, max (dot C.H x - β) 0 ∂C.mu D β) ∧
      (β ≤ 0 → C.leadW D ν β = slope C D C.ell * (D.index C.j - D.index C.ell) *
        ∫ x, max (β - dot C.H x) 0 ∂C.mu D β)

def forced (β : ℝ) (z : ℕ → V d) (x : V d) : ℕ → V d
  | 0 => x
  | n+1 => C.f D β (forced β z x n) + z n

def HingeGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
    let S := LinearMap.range (linear (C.cov D))
    ∀ β x, x ∈ tangent d →
      C.f D β x = C.A D x + (dot C.H x - β) • C.change D C.j +
        max (β - dot C.H x) 0 • (C.change D C.j + C.change D C.ell) ∧
      ∀ n : ℕ, (∀ j < n, ∀ u ∈ S, dot C.H ((C.A D ^ j) u) = 0) →
        ∀ u ∈ S, ∀ z : ℕ → V d,
          forced C D β z (x + u) n - forced C D β z x n = (C.A D ^ n) u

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

theorem supportStationary : Whittle.Support.QuotientGoal ∧
  Whittle.Support.GramianGoal ∧
  Whittle.Support.GaussianPathGoal ∧
  Whittle.Support.CommonComponentGoal ∧
  Whittle.Support.Lemma_4_2 ∧
  Whittle.Support.LawContinuityGoal ∧
  Whittle.Support.Lemma_4_4 ∧
  Whittle.Support.PriceIndependenceGoal ∧
  Whittle.Support.HingeGoal := by
  sorry

end Whittle.Proofs
