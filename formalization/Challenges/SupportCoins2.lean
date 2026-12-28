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

structure Arm (d : ℕ) where
  P : Bool → Mat d
  r : Bool → State d → ℝ

namespace Arm

variable (D : Arm d)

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

end Budget

variable {d : ℕ} {b : Budget}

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

def cut : Cut 4 := ⟨1/5, vec ![1/5, 16/125, 64/125, 4/25], 0, 1⟩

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

def lip : ℝ := 1/(1-d1)

theorem _root_.Whittle.Support.Coins.tau._proof_1 : Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))

def _root_.Whittle.Support.Coins.tau : Real :=
@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
  (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast Whittle.Support.Coins.tau._proof_1))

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

def invariantN (b : Budget) (ρ : PMF ℕ) : Prop :=
  (∀ n ∈ ρ.support, n ≤ b.N) ∧
    ∀ f : ℕ → ℝ, (∫ n, QN b f n ∂ρ.toMeasure) = ∫ n, f n ∂ρ.toMeasure

def Lemma_8_2 : Prop := ∀ b : Budget, (∃! ρ, invariantN b ρ) ∧
  (∀ ρ, invariantN b ρ → JN b = ∫ n, gN b n ∂ρ.toMeasure) ∧
  (∀ n ≤ b.N, Summable (seriesN b n) ∧ JN b + biasN b n = gN b n + QN b (biasN b) n) ∧
  (∀ n < b.N, |biasN b (n+1) - biasN b n| ≤ lip) ∧
  ∀ n : ℕ, n+2 ≤ b.N → biasN b (n+1) - biasN b n ≤ biasN b (n+2) - biasN b (n+1)

variable {b : Budget}

end Support.Coins

end Whittle

namespace Whittle.Proofs

theorem supportCoins2 : Whittle.Support.Coins.Lemma_8_2 := by
  sorry

end Whittle.Proofs
