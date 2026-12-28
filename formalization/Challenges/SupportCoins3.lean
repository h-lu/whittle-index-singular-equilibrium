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

def bit (a : Bool) : ℝ := if a then 1 else 0

namespace Arm

variable (D : Arm d)

def row (i : State d) (a : Bool) : V d := vec (D.P a i)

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

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d

abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}

abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)

abbrev Initial (d : ℕ) (b : Budget) := PMF (Pop d b)

abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)

variable {d : ℕ} {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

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

def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card

namespace Arm

variable (D : Arm d)

end Arm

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

def gN (b : Budget) (n : ℕ) : ℝ := (n - b.K : ℕ)

def massC (b : Budget) (n c : ℕ) : ℝ :=
  ((b.N-n).choose c : ℝ) * tau^c * (1-tau)^(b.N-n-c)

def coin (b : Budget) (n c : ℕ) (j : Fin b.N) : ℝ :=
  if j.val < n then cut.q
  else (if j.val < n+c then pC else pB) + if j.val < b.K then d1 else 0

def QN (b : Budget) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (b.N-n+1), massC b n c *
    ∑ z : Fin b.N → Bool,
      (∏ j, if z j then coin b n c j else 1 - coin b n c j) *
        f (Finset.univ.filter (fun j => z j = true)).card

def seriesN (b : Budget) (n k : ℕ) : ℝ :=
  (QN b)^[k] (gN b) n - (QN b)^[k] (gN b) 0

def biasN (b : Budget) (n : ℕ) : ℝ := ∑' k, seriesN b n k

def JN (b : Budget) : ℝ := gN b 0 + QN b (biasN b) 0

variable {b : Budget}

def _root_.Whittle.Support.Coins.stage : {b : Whittle.Budget} → (x : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) → (a : Whittle.Move b) → Real :=
fun {b : Whittle.Budget} (x : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (a : Whittle.Move b) =>
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
    (@Nat.cast.{0} Real Real.instNatCast
      (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)
        (@Whittle.counts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b x
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
        (@Whittle.activeCounts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b x a
          (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))))
    (@Nat.cast.{0} Real Real.instNatCast
      (@Whittle.activeCounts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b x a
        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 2)))))

def total (π : Policy 4 b) (ι : Initial 4 b) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range k, arm.expect π ι n fun h x => ∑ a, (π h x a).toReal * stage x a) / k

def _root_.Whittle.Support.Coins.AuxiliaryComparisonGoal : Prop :=
And
  (@Eq.{1} (Whittle.V (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (@Whittle.Cut.cost (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Variance.cut Whittle.Variance.arm (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
    (@Whittle.vec (Nat.succ (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
      (@Matrix.vecCons.{0} Real (Nat.succ (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Matrix.vecCons.{0} Real (Nat.succ (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Matrix.vecCons.{0} Real (Nat.succ (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
            (@Matrix.vecCons.{0} Real (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Matrix.vecEmpty.{0} Real)))))))
  (∀ (b : Whittle.Budget) (π : Whittle.Policy (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (ι : Whittle.Initial (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b),
    And
      (@LE.le.{0} Real Real.instLE (Whittle.Support.Coins.JN b)
        (@Filter.liminf.{0, 0} Real Nat (@ConditionallyCompleteLinearOrder.toConditionallyCompleteLattice.{0} Real Real.instConditionallyCompleteLinearOrder) (@Whittle.Support.Coins.total b π ι) (@Filter.atTop.{0} Nat Nat.instPreorder)))
      (∀ (k : Nat),
        @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) k →
          ∀ (hist : Whittle.Past (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (n : Nat),
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
              (@Whittle.Arm.expect (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b Whittle.Variance.arm π ι k
                fun (h : Whittle.Past (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (x : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) =>
                @ite.{1} Real
                  (And (@Eq.{1} (Whittle.Past (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) h hist)
                    (@Eq.{1} Nat
                      (@Whittle.counts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b x
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                      n))
                  (@instDecidableAnd (@Eq.{1} (Whittle.Past (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) h hist)
                    (@Eq.{1} Nat
                      (@Whittle.counts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b x
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                      n)
                    (@instDecidableEqList.{0} (Prod.{0, 0} (Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (Whittle.Move b))
                      (fun (a b_1 : Prod.{0, 0} (Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (Whittle.Move b)) =>
                        @instDecidableEqProd.{0, 0} (Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) (Whittle.Move b)
                          (fun (a b_2 : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) =>
                            @Fintype.decidablePiFintype.{0, 0} (Fin (Whittle.Budget.N b)) (fun (a : Fin (Whittle.Budget.N b)) => Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (fun (a : Fin (Whittle.Budget.N b)) => instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (Fin.fintype (Whittle.Budget.N b)) a b_2)
                          (fun (a b_2 : Whittle.Move b) =>
                            @Subtype.instDecidableEq.{1} (Finset.{0} (Fin (Whittle.Budget.N b))) (fun (x : Finset.{0} (Fin (Whittle.Budget.N b))) => @Eq.{1} Nat (@Finset.card.{0} (Fin (Whittle.Budget.N b)) x) (Whittle.Budget.K b))
                              (fun (a b_3 : Finset.{0} (Fin (Whittle.Budget.N b))) => @Finset.decidableEq.{0} (Fin (Whittle.Budget.N b)) (instDecidableEqFin (Whittle.Budget.N b)) a b_3) a b_2)
                          a b_1)
                      h hist)
                    (instDecidableEqNat
                      (@Whittle.counts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b x
                        (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))
                      n))
                  (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
                    (@Finset.sum.{0, 0} (Whittle.Move b) Real Real.instAddCommMonoid
                      (@Finset.univ.{0} (Whittle.Move b)
                        (@Subtype.fintype.{0} (Finset.{0} (Fin (Whittle.Budget.N b))) (fun (a : Finset.{0} (Fin (Whittle.Budget.N b))) => @Eq.{1} Nat (@Finset.card.{0} (Fin (Whittle.Budget.N b)) a) (Whittle.Budget.K b))
                          (fun (a : Finset.{0} (Fin (Whittle.Budget.N b))) => instDecidableEqNat (@Finset.card.{0} (Fin (Whittle.Budget.N b)) a) (Whittle.Budget.K b))
                          (@Finset.fintype.{0} (Fin (Whittle.Budget.N b)) (Fin.fintype (Whittle.Budget.N b)))))
                      fun (a : Whittle.Move b) =>
                      @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                        (ENNReal.toReal (@DFunLike.coe.{1, 1, 1} (PMF.{0} (Whittle.Move b)) (Whittle.Move b) (fun (x : Whittle.Move b) => ENNReal) (@PMF.instFunLike.{0} (Whittle.Move b)) (π h x) a))
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@Whittle.Support.Coins.stage b x a)
                          (@Finset.sum.{0, 0} (Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) Real Real.instAddCommMonoid
                            (@Finset.univ.{0} (Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b)
                              (@Pi.instFintype.{0, 0} (Fin (Whittle.Budget.N b)) (fun (a : Fin (Whittle.Budget.N b)) => Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (instDecidableEqFin (Whittle.Budget.N b))
                                (Fin.fintype (Whittle.Budget.N b)) fun (a : Fin (Whittle.Budget.N b)) => Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
                            fun (y : Whittle.Pop (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b) =>
                            @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Whittle.Arm.step (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b Whittle.Variance.arm x a y)
                              (Whittle.Support.Coins.biasN b
                                (@Whittle.counts (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) b y
                                  (@OfNat.ofNat.{0} (Whittle.State (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
                                    (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) Whittle.Support.Coins.VarianceDataGoal._proof_1 (nat_lit 0))))))))
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Whittle.Support.Coins.JN b) (Whittle.Support.Coins.biasN b n)))
                  (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))

end Support.Coins

end Whittle

namespace Whittle.Proofs

theorem supportCoins3 : Whittle.Support.Coins.AuxiliaryComparisonGoal := by
  sorry

end Whittle.Proofs
