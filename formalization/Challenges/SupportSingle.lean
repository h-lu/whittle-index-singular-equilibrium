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

def Nested : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ f f', D.optimalRule ν f →
  D.optimalRule ν' f' → ∀ i, f' i = true → f i = true

def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}

def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)

def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a

def feasibleLP (α : ℝ) (z : State d → Bool → ℝ) : Prop :=
  (∀ i a, 0 ≤ z i a) ∧ (∀ k, ∑ a, z k a = ∑ i, ∑ a, z i a * D.P a i k) ∧
  (∑ i, ∑ a, z i a) = 1 ∧ (∑ i, z i true) = α

def payoffLP (z : State d → Bool → ℝ) : ℝ := ∑ i, ∑ a, z i a * D.r a i

def relaxed (α : ℝ) : ℝ := sSup (D.payoffLP '' {z | D.feasibleLP α z})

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

def alpha : ℝ := (b.K : ℝ) / b.N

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

def gain (b : Budget) (ι : Initial d b) : ℝ := D.hard b ι - D.wValue b ι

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

def groupSize (m l : Counts d) (i : State d) (a : Bool) : ℕ :=
  if a then l i else m i - l i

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

abbrev Occupation (d : ℕ) := State d → Bool → ℝ

abbrev OnePath (d : ℕ) := ℕ → State d × Bool

abbrev OneRule (d : ℕ) := State d → PMF Bool

abbrev OnePolicy (d : ℕ) := List (State d × Bool) → State d → PMF Bool

variable {d : ℕ} {b : Budget}

def onePrefix (n : ℕ) (ω : OnePath d) : List (State d × Bool) :=
  (List.ofFn fun i : Fin n => ω i.val).reverse

def OneLaw (D : Arm d) (π : OnePolicy d) (x : State d) (ρ : Measure (OnePath d)) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ᵐ ω ∂ρ, (ω 0).1 = x) ∧
    ∀ n h i a j, ρ.real {ω | onePrefix n ω = h ∧ ω n = (i,a) ∧ (ω (n+1)).1 = j} =
      ρ.real {ω | onePrefix n ω = h ∧ (ω n).1 = i} * (π h i a).toReal * D.P a i j

def oneAverage (D : Arm d) (ν : ℝ) (ρ : Measure (OnePath d)) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, ∫ ω, D.r (ω k).2 (ω k).1 - ν * bit (ω k).2 ∂ρ) / n

def RecurrenceGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  (D.Recurrent ↔ ∀ f, let P := D.transition f
    (∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (P^n) i j) ∧
    ∀ i, ∀ l : ℕ, (∀ n : ℕ, 0 < n → 0 < (P^n) i i → l ∣ n) → l = 1)

def BellmanGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  Continuous D.gh ∧
  (∀ f, IsClosed {ν | D.optimalRule ν f} ∧ Convex ℝ {ν | D.optimalRule ν f} ∧
    ∃ a b : ℝ × V d, ∀ ν, D.optimalRule ν f → D.gh ν = ν • a + b) ∧
  ∀ ν : ℝ, (∃! z, D.Bellman ν z) ∧ D.Bellman ν (D.gh ν) ∧
    (∃ f, D.optimalRule ν f) ∧
    ∀ i a, 0 ≤ D.slack ν i a ∧ (D.slack ν i a = 0 ↔ D.optimalAction ν i a) ∧
      (D.optimalAction ν i a ↔ ∃ f, D.optimalRule ν f ∧ f i = a)

def ChargedGainGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  ∀ ν, (∀ π x, (∃! ρ, OneLaw D π x ρ) ∧ ∀ ρ, OneLaw D π x ρ →
    limsup (oneAverage D ν ρ) atTop ≤ (D.gh ν).1) ∧
  ∀ f, D.optimalRule ν f ↔ ∀ x ρ, OneLaw D (fun _ i => PMF.pure (f i)) x ρ →
    Tendsto (oneAverage D ν ρ) atTop (𝓝 (D.gh ν).1)

def ruleEquation (D : Arm d) (ν : ℝ) (f : Rule d) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)

def RowChangeGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  ∀ ν f, (∃! p, simplex p ∧ linear (D.transition f).transpose p = p) ∧
    (∃! z, ruleEquation D ν f z) ∧
    ∀ i, f i = false → let g := Function.update f i true
      ∀ p, simplex p → linear (D.transition g).transpose p = p →
      ∀ z z', ruleEquation D ν f z → ruleEquation D ν g z' →
        0 < p i ∧ z'.1 - z.1 =
          p i * (D.charged ν z.2 i true - D.charged ν z.2 i false)

def IndexGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  (D.Nested → D.Indexable) ∧ (D.Indexable →
    (∀ i, IsLeast {ν | D.optimalAction ν i false} (D.index i) ∧
      (∀ ν, D.optimalAction ν i false ↔ D.index i ≤ ν) ∧
      (∀ ν, ν ≤ D.index i → D.optimalAction ν i true)) ∧
    (D.Nested ↔ ∀ i ν, D.index i < ν → ¬D.optimalAction ν i true))

def oneFrequency (ω : OnePath d) (n : ℕ) (i : State d) (a : Bool) : ℝ :=
  ((Finset.range n).filter (fun k => ω k = (i,a))).card / (n : ℝ)

def Implements (z : Occupation d) (σ : OneRule d) : Prop :=
  ∀ i a, z i a = (∑ c, z i c) * (σ i a).toReal

def RelaxedRealizationGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  ∀ α z, D.feasibleLP α z →
    (∀ i, 0 < ∑ a, z i a) ∧ ∃ σ, Implements z σ ∧
    (∀ x, ∃ ρ, OneLaw D (fun _ => σ) x ρ ∧
      ∀ᵐ ω ∂ρ, ∀ i a, Tendsto (fun n => oneFrequency ω n i a) atTop (𝓝 (z i a))) ∧
    ∀ (N : ℕ) (x : Fin N → State d), 0 < N →
      ∃ ρ : Measure (Fin N → OnePath d), IsProbabilityMeasure ρ ∧
        (∀ l, OneLaw D (fun _ => σ) (x l) (ρ.map (fun ω => ω l))) ∧
        (∀ A : Fin N → Set (OnePath d), (∀ l, MeasurableSet (A l)) →
          ρ {ω | ∀ l, ω l ∈ A l} = ∏ l, ρ {ω | ω l ∈ A l}) ∧
        ∀ᵐ ω ∂ρ, ∀ i a, Tendsto
          (fun n => (∑ l, oneFrequency (ω l) n i a) / N) atTop (𝓝 (z i a))

def empirical (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) : Occupation d :=
  fun i a => (∑ k ∈ Finset.range n, D.expect π ι k fun h x =>
    ∑ u, (π h x u).toReal * (groupSize (counts x) (activeCounts x u) i a : ℝ) / b.N) / n

def OccupationLimitGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    (∀ n, D.cesaro π ι n = D.payoffLP (empirical D π ι n)) ∧
    (∀ k : ℕ → ℕ, StrictMono k → ∀ z,
      Tendsto (fun j => empirical D π ι (k j)) atTop (𝓝 z) → D.feasibleLP b.alpha z) ∧
    ∃ z, D.feasibleLP b.alpha z ∧ D.payoffLP z = D.upper π ι

def RelaxationGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  ConcaveOn ℝ (Set.Icc 0 1) D.relaxed ∧
  (∃ L : ℝ, 0 < L ∧ ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ β ∈ Set.Icc (0:ℝ) 1,
    |D.relaxed α - D.relaxed β| ≤ L * |α - β|) ∧
  (∃ n : ℕ, ∃ a b : Fin n → ℝ, ∀ α ∈ Set.Icc (0:ℝ) 1,
    IsLeast (Set.range (fun k => a k * α + b k)) (D.relaxed α)) ∧
  (∀ α ∈ Set.Icc (0:ℝ) 1, IsCompact {z | D.feasibleLP α z} ∧
    IsGreatest (D.payoffLP '' {z | D.feasibleLP α z}) (D.relaxed α)) ∧
  ∀ (b : Budget) ι, 0 ≤ D.lossOpt b ι ∧ 0 ≤ D.gain b ι ∧
    D.gain b ι = D.lossW b ι - D.lossOpt b ι

def splitGivenHigh {d : ℕ} (D : Arm d) (i j : State d) (p : ℝ) : Prop :=
  ∀ (b : Budget) (π : Policy d b) (ι : Initial d b) ρ, PopulationProcess D π ι ρ →
    ∀ n : ℕ, 1 ≤ n → ∀ h k l,
      let event := {ω | prefixAt n ω = h ∧ counts (ω n).1 i = k}
      ρ.real (event ∩ {ω | counts (ω n).1 j = l}) =
        ρ.real event * (((b.N-k).choose l : ℝ) * p^l * (1-p)^(b.N-k-l))

def ConditionalSplitGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ i j : State d, i ≠ j →
    ∀ p ∈ Set.Icc (0:ℝ) 1, (∀ a k, D.P a k j = p * (1-D.P a k i)) →
      splitGivenHigh D i j p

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

theorem supportSingle : Whittle.Support.RecurrenceGoal ∧
  Whittle.Support.BellmanGoal ∧
  Whittle.Support.ChargedGainGoal ∧
  Whittle.Support.RowChangeGoal ∧
  Whittle.Support.IndexGoal ∧
  Whittle.Support.RelaxedRealizationGoal ∧
  Whittle.Support.OccupationLimitGoal ∧
  Whittle.Support.RelaxationGoal ∧
  Whittle.Support.ConditionalSplitGoal := by
  sorry

end Whittle.Proofs
