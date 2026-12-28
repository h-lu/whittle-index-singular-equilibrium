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
def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h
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
def run (π : Policy d b) (test : Past d b → Pop d b → ℝ) :
    ℕ → Past d b → Pop d b → ℝ
  | 0, h, x => test h x
  | n+1, h, x => ∑ a : Move b, (π h x a).toReal *
      ∑ y : Pop d b, D.step x a y * run π test n ((x,a) :: h) y
def expect (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (test : Past d b → Pop d b → ℝ) : ℝ :=
  ∑ x, (ι x).toReal * D.run π test n [] x
end Arm
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
abbrev Counts (d : ℕ) := State d → ℕ
variable {d : ℕ} {b : Budget}
def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card
def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N
namespace Arm
variable (D : Arm d)
end Arm
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Support
variable {d : ℕ} {b : Budget}
abbrev LabeledPath (d : ℕ) (b : Budget) := ℕ → Pop d b × Move b
def prefixAt (n : ℕ) (ω : LabeledPath d b) : Past d b :=
  (List.ofFn (fun i : Fin n => ω i.val)).reverse
def PopulationProcess (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (ρ : Measure (LabeledPath d b)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ n g, (∫ ω, g (prefixAt n ω) (ω n).1 ∂ρ) = D.expect π ι n g
end Support
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
variable {d : ℕ}
def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S
namespace Cut
variable (C : Cut d) (D : Arm d)
end Cut
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Support
variable {d : ℕ} {b : Budget}
def ruleEquation (D : Arm d) (ν : ℝ) (f : Rule d) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)
end Support
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace LogArm
def split (a b c : ℝ) : State 4 → ℝ := ![a, b/8, 7*b/8, c]
def passive : Mat 4 := Matrix.of ![
  split (37/48) (1/48) (10/48), split (13/16) (1/16) (2/16),
  split (41/336) (293/336) (2/336), split (1/48) (1/48) (46/48)]
def arm : Arm 4 where
  P a := if a then Matrix.of (fun i => if i = 1 then split (1/16) (13/16) (2/16)
    else passive i) else passive
  r a := if a then ![1, 3/4, -1, -2] else 0
def cut : Cut 4 := ⟨7/48, vec ![7/48, 1/96, 7/96, 37/48], 0, 1⟩
def lattice (b : Budget) : Prop := 48 ∣ b.N ∧ 48 * b.K = 7 * b.N
def shortage (x : V 4) : ℝ := cut.q - x 0
end LogArm
end Whittle
namespace Whittle
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Support.Logarithmic
open LogArm
theorem _root_.Whittle.Support.Logarithmic.advantage._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
theorem _root_.Whittle.Support.Logarithmic.advantage._proof_2 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
theorem _root_.Whittle.Support.Logarithmic.advantage._proof_3 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))))
theorem _root_.Whittle.Support.Logarithmic.advantage._proof_4 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))
theorem _root_.Whittle.Support.Logarithmic.advantage._proof_5 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))
theorem _root_.Whittle.Support.Logarithmic.advantage._proof_6 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
def _root_.Whittle.Support.Logarithmic.advantage : (ν : Real) → Real :=
fun (ν : Real) =>
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
            (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
          ν)
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
            (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
          (@Max.max.{0} Real Real.instMax (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) ν)
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (@OfNat.ofNat.{0} Real (nat_lit 21) (@instOfNatAtLeastTwo.{0} Real (nat_lit 21) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_3))
          (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
        (@Max.max.{0} Real Real.instMax (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) ν)
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 9) (@instOfNatAtLeastTwo.{0} Real (nat_lit 9) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_5))
        (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
      (@Max.max.{0} Real Real.instMax
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
          (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_6))) ν)
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
theorem _root_.Whittle.Support.Logarithmic.PriceWitnessGoal._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
theorem _root_.Whittle.Support.Logarithmic.PriceWitnessGoal._proof_2 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 17) (instOfNatNat (nat_lit 17))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 17) (instOfNatNat (nat_lit 17))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))
theorem _root_.Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 : @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0)))
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
def _root_.Whittle.Support.Logarithmic.PriceWitnessGoal : Prop :=
have z : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) :=
  @HSMul.hSMul.{0, 0, 0} Real (Whittle.V (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
    (Whittle.V (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
    (@instHSMul.{0, 0} Real (Whittle.V (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
      (@WithLp.instSMul.{0, 0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        Real
        ((i : Whittle.State (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) →
          (fun (x : Whittle.State (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) => Real) i)
        (@Function.hasSMul.{0, 0, 0} (Whittle.State (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) Real Real (@instSMulOfMul.{0} Real Real.instMul))))
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
      (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
    (@Whittle.vec (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
      (@Matrix.vecCons.{0} Real (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
        (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 6) (@instOfNatAtLeastTwo.{0} Real (nat_lit 6) Real.instNatCast Whittle.Support.Logarithmic.PriceWitnessGoal._proof_1)))
        (@Matrix.vecCons.{0} Real (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
          (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
          (@Matrix.vecCons.{0} Real (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
            (@OfNat.ofNat.{0} Real (nat_lit 21) (@instOfNatAtLeastTwo.{0} Real (nat_lit 21) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_3))
            (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
              (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 18) (@instOfNatAtLeastTwo.{0} Real (nat_lit 18) Real.instNatCast Whittle.Support.Logarithmic.PriceWitnessGoal._proof_2))) (@Matrix.vecEmpty.{0} Real))))));
And (@Eq.{1} Real (@Whittle.mass (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) z) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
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
        (@Whittle.linear (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
          (@Matrix.transpose.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real
            (@HSub.hSub.{0, 0, 0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (@instHSub.{0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (@Matrix.sub.{0, 0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real.instSub))
              (@OfNat.ofNat.{0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                (@One.toOfNat1.{0} (Whittle.Mat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (@Matrix.one.{0, 0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real.instZero Real.instOne)))
              Whittle.LogArm.passive)))
        z)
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
        (@Whittle.Arm.row (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1)))
          Bool.true)
        (@Whittle.Arm.row (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1)))
          Bool.false)))
    (And (@StrictAnti.{0, 0} Real Real Real.instPreorder Real.instPreorder Whittle.Support.Logarithmic.advantage)
      (And (@Eq.{1} Real (Whittle.Support.Logarithmic.advantage (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
        (∀ (ν : Real),
          have f : Whittle.Rule (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) := fun (i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @Decidable.decide
              (And
                (@Ne.{1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) i
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
                (@LT.lt.{0} Real Real.instLT ν (@Whittle.Arm.r (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm Bool.true i)))
              (@instDecidableAnd
                (@Ne.{1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) i
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
                (@LT.lt.{0} Real Real.instLT ν (@Whittle.Arm.r (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm Bool.true i))
                (@instDecidableNot
                  (@Eq.{1} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) i
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
                  (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) i
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1)))))
                (Real.decidableLT ν (@Whittle.Arm.r (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm Bool.true i)));
          ∀ (w : Prod.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))),
            @Whittle.Support.ruleEquation (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm ν f w →
              @Eq.{1} Real
                (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                  (@Whittle.Arm.charged (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm ν (@Prod.snd.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) w)
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1)))
                    Bool.true)
                  (@Whittle.Arm.charged (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm ν (@Prod.snd.{0, 0} Real (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) w)
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1)))
                    Bool.false))
                (Whittle.Support.Logarithmic.advantage ν)))))
theorem _root_.Whittle.Support.Logarithmic.xy._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))
def _root_.Whittle.Support.Logarithmic.xy : (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) :=
fun (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
  @Whittle.vec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Whittle.LogArm.shortage m)
      (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
        (@HSub.hSub.{0, 0, 0}
          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
          Real
          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
          (@instHSub.{0}
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
            Real.instSub)
          (@HAdd.hAdd.{0, 0, 0}
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 2))))
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
            (@instHAdd.{0}
              ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
              Real.instAdd)
            (@WithLp.ofLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
            (@WithLp.ofLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 2)))))
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
            (@OfNat.ofNat.{0} Real (nat_lit 12) (@instOfNatAtLeastTwo.{0} Real (nat_lit 12) Real.instNatCast Whittle.Support.Logarithmic.xy._proof_1))))
        (@Matrix.vecEmpty.{0} Real)))
def _root_.Whittle.Support.Logarithmic.middle : (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Real :=
fun (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
  @Min.min.{0} Real Real.instMin (@Max.max.{0} Real Real.instMax (Whittle.LogArm.shortage m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
    (@WithLp.ofLp.{0}
      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
      ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
def _root_.Whittle.Support.Logarithmic.discrepancy : (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Real :=
fun (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
  @HSub.hSub.{0, 0, 0}
    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
    (@instHSub.{0}
      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
      Real.instSub)
    (@WithLp.ofLp.{0}
      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
      ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
    (@HDiv.hDiv.{0, 0, 0}
      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
      Real
      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
      (@instHDiv.{0}
        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
        (@DivInvMonoid.toDiv.{0}
          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
          Real.instDivInvMonoid))
      (@HAdd.hAdd.{0, 0, 0}
        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 2))))
        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
        (@instHAdd.{0}
          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
          Real.instAdd)
        (@WithLp.ofLp.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
        (@WithLp.ofLp.{0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
          ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 2)))))
      (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
theorem _root_.Whittle.Support.Logarithmic.predictor._proof_1 : @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0)))
  (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
theorem _root_.Whittle.Support.Logarithmic.predictor._proof_2 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))
def _root_.Whittle.Support.Logarithmic.predictor : (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) :=
fun (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
  @Whittle.vec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
    (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
          (@HMul.hMul.{0, 0, 0} Real
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
            Real (@instHMul.{0} Real Real.instMul)
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
              (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
              (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
            (@WithLp.ofLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i) (Whittle.Support.Logarithmic.xy m)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0)))))
          (@HMul.hMul.{0, 0, 0} Real
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 1))))
            Real (@instHMul.{0} Real Real.instMul)
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
              (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
              (@OfNat.ofNat.{0} Real (nat_lit 16) (@instOfNatAtLeastTwo.{0} Real (nat_lit 16) Real.instNatCast Whittle.Support.Logarithmic.predictor._proof_2)))
            (@WithLp.ofLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i) (Whittle.Support.Logarithmic.xy m)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 1))))))
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
            (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
          (Whittle.Support.Logarithmic.middle m)))
      (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real
            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 1))))
            Real (@instHMul.{0} Real Real.instMul)
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
              (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
              (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
            (@WithLp.ofLp.{0}
              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i) (Whittle.Support.Logarithmic.xy m)
              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1)
                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 1)))))
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
              (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
              (@OfNat.ofNat.{0} Real (nat_lit 4) (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_2)))
            (Whittle.Support.Logarithmic.middle m)))
        (@Matrix.vecEmpty.{0} Real)))
variable {b : Budget}
abbrev Groups (b : Budget) := Fin b.N → State 3
def group : State 4 → State 3 := ![0,1,1,2]
def comp (x : Pop 4 b) := proportions b (counts x)
def groupEvent (n : ℕ) (h : Past 4 b) (g : Groups b) : Set (LabeledPath 4 b) :=
  {ω | prefixAt n ω = h ∧ group ∘ (ω n).1 = g}
def error (x y : Pop 4 b) : V 2 := b.t⁻¹ • (xy (comp y) - predictor (comp x))
def _root_.Whittle.Support.Logarithmic.hit : {b : Whittle.Budget} → (r : Real) → (x : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) → Prop :=
fun {b : Whittle.Budget} (r : Real) (x : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) =>
  Or (@LE.le.{0} Real Real.instLE r (Whittle.LogArm.shortage (@Whittle.Support.Logarithmic.comp b x)))
    (@LT.lt.{0}
      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
      Real.instLT
      (@WithLp.ofLp.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) (@Whittle.Support.Logarithmic.comp b x)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1))))
      r)
def Lemma_3_2 : Prop := ∀ r : ℝ, 0 < r → r < 1/768 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b →
    ∀ (ι : Initial 4 b) ρ, PopulationProcess arm wip ι ρ → ∀ n : ℕ, 1 ≤ n →
      ∀ h g, c * ρ.real (groupEvent n h g) ≤
        ρ.real (groupEvent n h g ∩
          {ω | ∃ k : ℕ, k ≤ ⌈C * Real.log b.N⌉₊ ∧ hit r (ω (n+k)).1})
def _root_.Whittle.Support.Logarithmic.jordan : (v : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → Real :=
fun (v : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
    (@HMul.hMul.{0, 0, 0} Real
      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
      Real (@instHMul.{0} Real Real.instMul)
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
        (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
      (@WithLp.ofLp.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i) v
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0)))))
    (@HMul.hMul.{0, 0, 0} Real
      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 1))))
      Real (@instHMul.{0} Real Real.instMul)
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_1))
        (@OfNat.ofNat.{0} Real (nat_lit 16) (@instOfNatAtLeastTwo.{0} Real (nat_lit 16) Real.instNatCast Whittle.Support.Logarithmic.predictor._proof_2)))
      (@WithLp.ofLp.{0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
        ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i) v
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 1)))))
def scaled (x : Pop 4 b) : V 2 := b.t⁻¹ • xy (comp x)
def _root_.Whittle.Support.Logarithmic.JordanGoal : Prop :=
And
  (∀ (m : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))),
    @Whittle.simplex (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) m →
      @Eq.{1} Real (Whittle.Support.Logarithmic.discrepancy m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
        @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Whittle.LogArm.shortage m) →
          @LE.le.{0} Real Real.instLE (Whittle.LogArm.shortage m)
              (@WithLp.ofLp.{0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) m
                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Logarithmic.PriceWitnessGoal._proof_3 (nat_lit 1)))) →
            have y : Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) :=
              Whittle.Support.Logarithmic.xy
                (@Whittle.Arm.fluid (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.arm (@Whittle.Cut.q (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.LogArm.cut) m);
            And
              (@Eq.{1}
                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                (@WithLp.ofLp.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                  ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i) y
                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                (@HAdd.hAdd.{0, 0, 0}
                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                  Real
                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                  (@instHAdd.{0}
                    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                    Real.instAdd)
                  (@HMul.hMul.{0, 0, 0}
                    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                    Real
                    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                    (@instHMul.{0}
                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      Real.instMul)
                    (@HDiv.hDiv.{0, 0, 0}
                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      (@instHDiv.{0}
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        (@DivInvMonoid.toDiv.{0}
                          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                          Real.instDivInvMonoid))
                      (@OfNat.ofNat.{0}
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        (nat_lit 9)
                        (@instOfNatAtLeastTwo.{0}
                          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                          (nat_lit 9) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_5))
                      (@OfNat.ofNat.{0}
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        (nat_lit 8)
                        (@instOfNatAtLeastTwo.{0}
                          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                          (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
                    (Whittle.LogArm.shortage m))
                  (Whittle.Support.Logarithmic.jordan (Whittle.Support.Logarithmic.xy m))))
              (@Eq.{1} Real (Whittle.Support.Logarithmic.jordan y)
                (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                  (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                    (@OfNat.ofNat.{0} Real (nat_lit 9) (@instOfNatAtLeastTwo.{0} Real (nat_lit 9) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_5))
                    (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
                  (Whittle.Support.Logarithmic.jordan (Whittle.Support.Logarithmic.xy m)))))
  (∀ (b : Whittle.Budget),
    Whittle.LogArm.lattice b →
      ∀ (r : Real),
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r →
          @LT.lt.{0} Real Real.instLT r
              (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                (@OfNat.ofNat.{0} Real (nat_lit 768) (@instOfNatAtLeastTwo.{0} Real (nat_lit 768) Real.instNatCast Whittle.Support.Logarithmic.Lemma_3_2._proof_1))) →
            ∀ (x y : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b),
              Not (@Whittle.Support.Logarithmic.hit b r x) →
                @LE.le.{0}
                    ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                    Real.instLE
                    (@OfNat.ofNat.{0}
                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      (nat_lit 0)
                      (@Zero.toOfNat0.{0}
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        Real.instZero))
                    (@WithLp.ofLp.{0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                      ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                      (@Whittle.Support.Logarithmic.scaled b x)
                      (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0)))) →
                  And
                    (@Eq.{1}
                      ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      (@WithLp.ofLp.{0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                        ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                        (@Whittle.Support.Logarithmic.scaled b y)
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                      (@HAdd.hAdd.{0, 0, 0}
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                        (@instHAdd.{0}
                          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                          Real.instAdd)
                        (@HAdd.hAdd.{0, 0, 0}
                          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                          Real
                          ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                            (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                          (@instHAdd.{0}
                            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                            Real.instAdd)
                          (@HMul.hMul.{0, 0, 0}
                            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                            ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                            (@instHMul.{0}
                              ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                              Real.instMul)
                            (@HDiv.hDiv.{0, 0, 0}
                              ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                              ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                              ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                              (@instHDiv.{0}
                                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                                (@DivInvMonoid.toDiv.{0}
                                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                                  Real.instDivInvMonoid))
                              (@OfNat.ofNat.{0}
                                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                                (nat_lit 9)
                                (@instOfNatAtLeastTwo.{0}
                                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                                  (nat_lit 9) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_5))
                              (@OfNat.ofNat.{0}
                                ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                                (nat_lit 8)
                                (@instOfNatAtLeastTwo.{0}
                                  ((fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                                    (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                      (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))
                                  (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
                            (@WithLp.ofLp.{0}
                              (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                                (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                                  PiLp.innerProductSpace._proof_1))
                              ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                              (@Whittle.Support.Logarithmic.scaled b x)
                              (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                                (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0)))))
                          (Whittle.Support.Logarithmic.jordan (@Whittle.Support.Logarithmic.scaled b x)))
                        (@WithLp.ofLp.{0}
                          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast.{0} ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))
                          ((i : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → (fun (x : Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                          (@Whittle.Support.Logarithmic.error b x y)
                          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0)
                            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Whittle.Support.Logarithmic.predictor._proof_1 (nat_lit 0))))))
                    (@Eq.{1} Real (Whittle.Support.Logarithmic.jordan (@Whittle.Support.Logarithmic.scaled b y))
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                            (@OfNat.ofNat.{0} Real (nat_lit 9) (@instOfNatAtLeastTwo.{0} Real (nat_lit 9) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_5))
                            (@OfNat.ofNat.{0} Real (nat_lit 8) (@instOfNatAtLeastTwo.{0} Real (nat_lit 8) Real.instNatCast Whittle.Support.Logarithmic.advantage._proof_4)))
                          (Whittle.Support.Logarithmic.jordan (@Whittle.Support.Logarithmic.scaled b x)))
                        (Whittle.Support.Logarithmic.jordan (@Whittle.Support.Logarithmic.error b x y)))))
end Support.Logarithmic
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
theorem supportLogarithmic8 : Whittle.Support.Logarithmic.JordanGoal := by
  sorry
end Whittle.Proofs
