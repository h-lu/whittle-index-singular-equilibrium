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

def optimalRule (ν : ℝ) (f : Rule d) : Prop :=
  ∃ z, D.Bellman ν z ∧ ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)

def Indexable : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ i,
  D.optimalAction ν i false → D.optimalAction ν' i false

def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}

def Standard : Prop := D.Stochastic ∧ D.Recurrent ∧ D.Indexable ∧ Antitone D.index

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

def priorityReward (α : ℝ) (m : V d) : ℝ :=
  ∑ i, ((m i - allocation α m i) * D.r false i + allocation α m i * D.r true i)

def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p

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

end Budget

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d

abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}

abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)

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

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev Counts (d : ℕ) := State d → ℕ

variable {d : ℕ} {b : Budget}

def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card

def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N

def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N

def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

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

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} {b : Budget}

def countReward (D : Arm d) (b : Budget) (m l : Counts d) : ℝ :=
  (∑ i, ∑ a, (groupSize m l i a : ℝ) * D.r a i) / b.N

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

abbrev Occupation (d : ℕ) := State d → Bool → ℝ

variable {d : ℕ} {b : Budget}

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ}

def priorityMass (α : ℝ) (m : V d) : Occupation d := fun i a =>
  if a then Arm.allocation α m i else m i - Arm.allocation α m i

def dualPrice (D : Arm d) (q : ℝ) (p : V d) (ν : ℝ) : Prop :=
  (∃ i, 0 < Arm.allocation q p i ∧ Arm.allocation q p i < p i ∧ ν = D.index i) ∨
  ∃ j l, atCut q p j ∧ l.val = j.val + 1 ∧ ν ∈ Set.Icc (D.index l) (D.index j)

def FixedPointGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Standard →
  ∀ q p, D.Fixed q p → D.feasibleLP q (priorityMass q p) ∧ (∀ i, 0 < p i) ∧
    (∀ j j', atCut q p j → atCut q p j' → j = j') ∧
    (Regular q p ↔ ∃! i, 0 < Arm.allocation q p i ∧ Arm.allocation q p i < p i) ∧
    (∃ ν, dualPrice D q p ν) ∧ D.priorityReward q p = D.relaxed q ∧
    ∀ ν, dualPrice D q p ν → D.relaxed q = (D.gh ν).1 + ν * q ∧
      ∀ i a, 0 < priorityMass q p i a → D.slack ν i a = 0

def StrictCutGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → (∀ ν ∈ C.prices D, D.optimalRule ν C.high ∧
    ∀ i, D.slack ν i (C.high i) = 0) ∧
  ∀ ν ∈ Set.Ioo (D.index C.ell) (D.index C.j),
    (C.Strict D ν ↔ ∀ f, D.optimalRule ν f → f = C.high) ∧
    (C.Strict D ν → ∀ z, D.feasibleLP C.q z → D.payoffLP z = D.relaxed C.q →
      z = priorityMass C.q C.p)

def PriorityMeanGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  (∃ L : ℝ, 0 < L ∧ ∀ α β m m',
    ‖D.fluid α m - D.fluid β m'‖ + |D.priorityReward α m - D.priorityReward β m'| ≤
      L * (|α - β| + ‖m - m'‖)) ∧
  ∀ (b : Budget) m, ValidCounts b m →
    let l := wCounts b m
    Feasible b m l ∧ (∀ i, Arm.allocation b.alpha (proportions b m) i = (l i : ℝ) / b.N) ∧
    D.priorityReward b.alpha (proportions b m) = countReward D b m l ∧
    D.fluid b.alpha (proportions b m) =
      ∑ y : Draws m l, D.drawWeight y • proportions b (destinations y)

def Polyhedral (F : V d → V d) : Prop :=
  ∃ n : ℕ, ∃ k : Fin n → ℕ, ∃ a : (j : Fin n) → Fin (k j) → V d,
    ∃ b : (j : Fin n) → Fin (k j) → ℝ, ∃ L : Fin n → V d →ₗ[ℝ] V d, ∃ v : Fin n → V d,
      (∀ m, simplex m → ∃ j, ∀ i, dot (a j i) m ≤ b j i) ∧
      ∀ m, simplex m → ∀ j, (∀ i, dot (a j i) m ≤ b j i) → F m = L j m + v j

def Lemma_2_3 : Prop :=
  ∀ (d : ℕ) (F : V d → V d) (p : V d), simplex p → F p = p →
    ContinuousOn F {m | simplex m} → (∀ m, simplex m → simplex (F m)) → Polyhedral F →
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖F^[n] m - p‖ < ε) →
    ∃ h : ℕ, 0 < h ∧ ∀ m, simplex m → ‖F^[h] m - p‖ ≤ ‖m - p‖ / 2

def AttractionGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ q p, D.Fixed q p →
  Polyhedral (D.fluid q) ∧ ContinuousOn (D.fluid q) {m | simplex m} ∧
  (∀ m, simplex m → simplex (D.fluid q m)) ∧
  (D.Uniform q p ↔ D.Pointwise q p ∧ D.Stable q p) ∧ (D.Uniform q p ↔ D.Halving q p)

def ConditionalConcentrationGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (b : Budget) m l, Feasible b m l →
    let center := ∑ y : Draws m l, D.drawWeight y • proportions b (destinations y)
    (∑ y : Draws m l, D.drawWeight y *
      Real.exp (c * b.N * ‖proportions b (destinations y) - center‖^2)) ≤ C

def BlockGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ q p,
  D.Fixed q p → D.Halving q p → ∃ (h : ℕ) (c C : ℝ), 0 < h ∧ 0 < c ∧ 0 < C ∧
    ∀ (b : Budget) (x : Pop d b),
      D.run wip (fun _ y => Real.exp (c * b.N *
        (max (‖proportions b (counts y) - p‖ - ‖proportions b (counts x) - p‖ / 2 -
          C * |b.alpha - q|) 0)^2)) h [] x ≤ C

def ZeroSlackNeighborhoodGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Standard → ∀ q p, D.Fixed q p →
    (Regular q p ∨ ∃ j l : State d, atCut q p j ∧ l.val = j.val + 1 ∧ D.index j = D.index l) →
    ∃ ε ν : ℝ, 0 < ε ∧ dualPrice D q p ν ∧ D.relaxed q = (D.gh ν).1 + ν * q ∧
      ∀ α m, simplex m → |α-q| + ‖m-p‖ < ε →
        ∀ i a, 0 < priorityMass α m i a → D.slack ν i a = 0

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

theorem supportFluid : Whittle.Support.FixedPointGoal ∧
  Whittle.Support.StrictCutGoal ∧
  Whittle.Support.PriorityMeanGoal ∧
  Whittle.Support.Lemma_2_3 ∧
  Whittle.Support.AttractionGoal ∧
  Whittle.Support.ConditionalConcentrationGoal ∧
  Whittle.Support.BlockGoal ∧
  Whittle.Support.ZeroSlackNeighborhoodGoal := by
  sorry

end Whittle.Proofs
