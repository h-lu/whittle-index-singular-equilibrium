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

def feasibleLP (α : ℝ) (z : State d → Bool → ℝ) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧ (∀ k, ∑ a, z k a = ∑ i, ∑ a, z i a * D.P a i k) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = α

def payoffLP (z : State d → Bool → ℝ) : ℝ := ∑ i, ∑ a, z i a * D.r a i

def relaxed (α : ℝ) : ℝ := sSup (D.payoffLP '' {z | D.feasibleLP α z})

def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)

def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)

def Uniform (q : ℝ) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖(D.fluid q)^[n] m - p‖ < ε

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

def alpha : ℝ := (b.K : ℝ) / b.N

def t : ℝ := (Real.sqrt b.N)⁻¹

def beta (q : ℝ) : ℝ := ((b.K : ℝ) - b.N * q) / Real.sqrt b.N

end Budget

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d

abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}

abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)

abbrev Initial (d : ℕ) (b : Budget) := PMF (Pop d b)

abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)

variable {d : ℕ} {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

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

def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)

def reward (x : Pop d b) (a : Move b) : ℝ :=
  (∑ l, D.r (act a l) (x l)) / b.N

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

def hard (b : Budget) (ι : Initial d b) : ℝ := ⨆ π : Policy d b, D.upper π ι

def wValue (b : Budget) (ι : Initial d b) : ℝ := D.upper wip ι

def lossW (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.wValue b ι

def lossOpt (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.hard b ι

end Arm

abbrev Quantity (d : ℕ) := (b : Budget) → Initial d b → ℝ

def TwoSided (domain : Budget → Prop) (scale : Budget → ℝ) (v : Quantity d) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → domain b →
    ∀ ι, c * scale b ≤ v b ι ∧ v b ι ≤ C * scale b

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

def visible : Submodule ℝ (V d) := tangent d ⊓ (C.invisible D)ᗮ

def proj : V d →L[ℝ] V d := (C.visible D).starProjection

def cov : Mat d := ∑ i, C.p i • catCov (D.row i (C.high i))

def Rank : Prop := ∀ y ∈ C.visible D, ∃ z : V d, C.proj D (linear (C.cov D) z) = y

def w (β : ℝ) (x : V d) : V d :=
  max (dot C.H x - β) 0 • e C.j + max (β - dot C.H x) 0 • e C.ell

def f (β : ℝ) (x : V d) : V d := C.drift D x (C.w β x)

def wCost (ν β : ℝ) (x : V d) : ℝ := dot (C.cost D ν) (C.w β x)

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def l1 (x : V d) : ℝ := ∑ i, |x i|

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Cut

variable {d : ℕ} (C : Cut d) (D : Arm d)

def deterministicCosts (ν : ℝ) (x : V d) (n : ℕ) : ℝ :=
  C.wCost D ν 0 ((C.f D 0)^[n] x)

def DW (ν : ℝ) (x : V d) : ℝ := ∑' n, C.deterministicCosts D ν x n

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Printed

def passive : Mat 3 := (1/10^8 : ℝ) • Matrix.of ![
  ![30368587,25184515,44446898],
  ![40839084,41334941,17825975],
  ![66146205,18408290,15445505]]

def active : Mat 3 := (1/10^8 : ℝ) • Matrix.of ![
  ![23763148,42381178,33855674],
  ![54401527,27028947,18569526],
  ![6938943,38776507,54284550]]

def arm (transfer : Bool) : Arm 3 where
  P a :=
    let ε : ℝ := if transfer then 4039579407/15414669800000000 else 0
    if a then active + Matrix.of (fun i => if i = 0 then ![ε,0,-ε] else 0)
    else passive
  r a i := if a then ![99663977,22770951,17300611] i / (10^8 : ℝ) else 0

def cut (transfer : Bool) : Cut 3 :=
  if transfer then
    ⟨2/5, vec ![2/5, 139987226/385366745, 91232821/385366745], 0, 1⟩
  else
    ⟨1544082906852485/3860207940394447,
      vec ![1544082906852485/3860207940394447, 1402248056144190/3860207940394447,
        913876977397772/3860207940394447], 0, 1⟩

def prices (transfer : Bool) : State 3 → ℝ :=
  if transfer then
    ![99663977/100000000, 115418146629481372418857/371084806434529100000000,
      -11536766821007135240593286778767/35159328877744428910840200000000]
  else
    ![99663977/100000000, 100990889798929293042257/324699256124955550000000,
      -74842762808015354780839/228090128554508400000000]

def middle (transfer : Bool) : ℝ := (prices transfer 0 + prices transfer 1) / 2

end Printed

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Reset

theorem _root_.Whittle.Reset.arm._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

def _root_.Whittle.Reset.arm : Whittle.Arm (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) :=
@Whittle.Arm.mk (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
  (fun (x : Bool) =>
    @DFunLike.coe.{1, 1, 1}
      (Equiv.{1, 1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
        (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real))
      (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
      (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) =>
        Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
      (@EquivLike.toFunLike.{1, 1, 1}
        (Equiv.{1, 1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
          (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real))
        (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
        (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
        (@Equiv.instEquivLike.{1, 1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
          (Matrix.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)))
      (@Matrix.of.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
      fun (x x_1 : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
      @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Reset.arm._proof_1)))
  fun (a : Bool) =>
  @ite.{1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) (@Eq.{1} Bool a Bool.true) (instDecidableEqBool a Bool.true)
    (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
      (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Matrix.vecEmpty.{0} Real)))
    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) (nat_lit 0)
      (@Zero.toOfNat0.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real)
        (@Pi.instZero.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (a : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
          fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.instZero)))

theorem _root_.Whittle.Reset.cut._proof_1 : @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0)))
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))

def _root_.Whittle.Reset.cut : Whittle.Cut (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) :=
@Whittle.Cut.mk (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
  (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
    (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Reset.arm._proof_1)))
  (@Whittle.vec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Reset.arm._proof_1)))
      (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Reset.arm._proof_1)))
        (@Matrix.vecEmpty.{0} Real))))
  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut._proof_1 (nat_lit 0)))
  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut._proof_1 (nat_lit 1)))

end Reset

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

theorem _root_.Whittle.Support.ResetGoal._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

def _root_.Whittle.Support.ResetGoal : Prop :=
And
  (@Whittle.Arm.Uniform (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.arm (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut)
    (@Whittle.Cut.p (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut))
  (And
    (@Whittle.Cut.Strict (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut Whittle.Reset.arm
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Support.ResetGoal._proof_1))))
    (And (@Whittle.Cut.Rank (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut Whittle.Reset.arm)
      (And
        (∀ (b : Whittle.Budget) (ι : Whittle.Initial (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b) (π : Whittle.Policy (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b) (n : Nat),
          @LE.le.{0} Real Real.instLE (@Whittle.Arm.meanReward (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b Whittle.Reset.arm π ι n)
            (@Whittle.Arm.meanReward (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b Whittle.Reset.arm (@Whittle.wip (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) b) ι n))
        (And
          (@Whittle.TwoSided (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (fun (b : Whittle.Budget) => @Eq.{1} Real (Whittle.Budget.alpha b) (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut)) Whittle.Budget.t
            (@Whittle.Arm.lossW (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.arm))
          (@Whittle.TwoSided (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (fun (b : Whittle.Budget) => @Eq.{1} Real (Whittle.Budget.alpha b) (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.cut)) Whittle.Budget.t
            (@Whittle.Arm.lossOpt (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Reset.arm))))))

theorem _root_.Whittle.Support.PrintedGoal._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 54) (instOfNatNat (nat_lit 54))))

theorem _root_.Whittle.Support.PrintedGoal._proof_2 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))

theorem _root_.Whittle.Support.PrintedGoal._proof_3 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 6002) (instOfNatNat (nat_lit 6002))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 6002) (instOfNatNat (nat_lit 6002))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 6001) (instOfNatNat (nat_lit 6001))))

theorem _root_.Whittle.Support.PrintedGoal._proof_4 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))

theorem _root_.Whittle.Support.PrintedGoal._proof_5 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 575) (instOfNatNat (nat_lit 575))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 575) (instOfNatNat (nat_lit 575))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 574) (instOfNatNat (nat_lit 574))))

theorem _root_.Whittle.Support.PrintedGoal._proof_6 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))

theorem _root_.Whittle.Support.PrintedGoal._proof_7 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 365) (instOfNatNat (nat_lit 365))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 365) (instOfNatNat (nat_lit 365))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 364) (instOfNatNat (nat_lit 364))))

theorem _root_.Whittle.Support.PrintedGoal._proof_8 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 160) (instOfNatNat (nat_lit 160))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 160) (instOfNatNat (nat_lit 160))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 159) (instOfNatNat (nat_lit 159))))

theorem _root_.Whittle.Support.PrintedGoal._proof_9 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))

def _root_.Whittle.Support.PrintedGoal : Prop :=
And
  (∀ (transfer : Bool),
    have C : Whittle.Cut (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) := Whittle.Printed.cut transfer;
    have D : Whittle.Arm (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) := Whittle.Printed.arm transfer;
    have ν : Real := Whittle.Printed.middle transfer;
    have x : Whittle.V (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) :=
      @Whittle.vec (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
        (@Matrix.vecCons.{0} Real (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
          (@Matrix.vecCons.{0} Real (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Matrix.vecEmpty.{0} Real))));
    have u : Whittle.V (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) :=
      @Whittle.vec (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
        (@Matrix.vecCons.{0} Real (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Matrix.vecCons.{0} Real (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
              (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Support.ResetGoal._proof_1)))
            (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Support.ResetGoal._proof_1)))
              (@Matrix.vecEmpty.{0} Real))));
    have f : (x : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) :=
      @Whittle.Cut.f (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) C D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero));
    have y : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) := @Whittle.Cut.drift (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) C D x u;
    And
      (∀ (α : Real),
        @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
            (@Set.Icc.{0} Real Real.instPreorder (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) α →
          ∀ (m m' : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
            @Whittle.simplex (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) m →
              @Whittle.simplex (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) m' →
                @LE.le.{0} Real Real.instLE
                  (@Whittle.Support.l1 (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                    (@HSub.hSub.{0, 0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                      (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                      (@instHSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                        (@SubNegMonoid.toSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (@AddGroup.toSubNegMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                            (@AddCommGroup.toAddGroup.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                              (@WithLp.instAddCommGroup.{0}
                                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                    PiLp.innerProductSpace._proof_1))
                                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) => Real) i)
                                (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) => Real)
                                  fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) => Real.instAddCommGroup))))))
                      (@Whittle.Arm.fluid (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) D α m) (@Whittle.Arm.fluid (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) D α m')))
                  (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                      (@OfNat.ofNat.{0} Real (nat_lit 56) (@instOfNatAtLeastTwo.{0} Real (nat_lit 56) Real.instNatCast Whittle.Support.PrintedGoal._proof_1))
                      (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast Whittle.Support.PrintedGoal._proof_2)))
                    (@Whittle.Support.l1 (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                      (@HSub.hSub.{0, 0, 0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                        (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                        (@instHSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (@SubNegMonoid.toSub.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                            (@AddGroup.toSubNegMonoid.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                              (@AddCommGroup.toAddGroup.{0} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                                (@WithLp.instAddCommGroup.{0}
                                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                      PiLp.innerProductSpace._proof_1))
                                  ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) => Real) i)
                                  (@Pi.addCommGroup.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) => Real)
                                    fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) => Real.instAddCommGroup))))))
                        m m'))))
      (And
        (@LT.lt.{0} Real Real.instLT
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 6003) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6003) Real.instNatCast Whittle.Support.PrintedGoal._proof_3))
            (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast Whittle.Support.PrintedGoal._proof_4)))
          (@Finset.sum.{0, 0} Nat Real Real.instAddCommMonoid (Finset.range (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) fun (i : Nat) =>
            @Whittle.Cut.wCost (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) C D ν (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
              (@Nat.iterate.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) f i x)))
        (And
          (@LT.lt.{0} Real Real.instLT
            (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
              (@Whittle.dot (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Whittle.Cut.cost (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) C D ν) u)
              (@Finset.sum.{0, 0} Nat Real Real.instAddCommMonoid (Finset.range (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Nat) =>
                @Whittle.Cut.wCost (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) C D ν (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@Nat.iterate.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) f i y)))
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
              (@OfNat.ofNat.{0} Real (nat_lit 576) (@instOfNatAtLeastTwo.{0} Real (nat_lit 576) Real.instNatCast Whittle.Support.PrintedGoal._proof_5))
              (@OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast Whittle.Support.PrintedGoal._proof_6))))
          (And
            (@LT.lt.{0} Real Real.instLT
              (@Whittle.Support.l1 (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                (@Nat.iterate.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) f (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) y))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 366) (@instOfNatAtLeastTwo.{0} Real (nat_lit 366) Real.instNatCast Whittle.Support.PrintedGoal._proof_7))
                (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast Whittle.Support.PrintedGoal._proof_4))))
            (@LT.lt.{0} Real Real.instLT
              (@Whittle.Cut.DW (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) C D ν
                (@Nat.iterate.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) f (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) y))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 161) (@instOfNatAtLeastTwo.{0} Real (nat_lit 161) Real.instNatCast Whittle.Support.PrintedGoal._proof_8))
                (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast Whittle.Support.PrintedGoal._proof_4))))))))
  (∀ (B : Nat → Whittle.Budget),
    @Filter.Tendsto.{0, 0} Nat Nat (fun (n : Nat) => Whittle.Budget.N (B n)) (@Filter.atTop.{0} Nat Nat.instPreorder) (@Filter.atTop.{0} Nat Nat.instPreorder) →
      (∀ (n : Nat),
          @Eq.{1} Real (Whittle.Budget.alpha (B n))
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
              (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Support.ResetGoal._proof_1))
              (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast Whittle.Support.PrintedGoal._proof_9)))) →
        @Filter.Tendsto.{0, 0} Nat Real (fun (n : Nat) => Whittle.Budget.beta (B n) (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (Whittle.Printed.cut Bool.false))) (@Filter.atTop.{0} Nat Nat.instPreorder)
          (@Filter.atTop.{0} Real Real.instPreorder))

namespace Boundary

open Family

end Boundary

namespace Boundary

open Family

end Boundary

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

theorem supportOrders3 : Whittle.Support.PrintedGoal := by
  sorry

end Whittle.Proofs
