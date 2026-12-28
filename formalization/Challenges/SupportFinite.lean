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

def mass (x : V d) : ℝ := ∑ i, x i

def simplex (x : V d) : Prop := (∀ i, 0 ≤ x i) ∧ mass x = 1

structure Arm (d : ℕ) where
  P : Bool → Mat d
  r : Bool → State d → ℝ

namespace Arm

variable (D : Arm d)

def row (i : State d) (a : Bool) : V d := vec (D.P a i)

def Stochastic : Prop := 0 < d ∧ ∀ i a, simplex (D.row i a)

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

def lower (π : Policy d b) (ι : Initial d b) : ℝ := liminf (D.cesaro π ι) atTop

def hard (b : Budget) (ι : Initial d b) : ℝ := ⨆ π : Policy d b, D.upper π ι

def orderValue (rank : State d → ℕ) (b : Budget) (ι : Initial d b) : ℝ :=
  D.upper (priority rank) ι

end Arm

def Approaches (q β : ℝ) (B : ℕ → Budget) : Prop :=
  Tendsto (fun n => (B n).N) atTop atTop ∧ Tendsto (fun n => (B n).beta q) atTop (𝓝 β)

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev Counts (d : ℕ) := State d → ℕ

abbrev CountLaw (d : ℕ) := PMF (Counts d)

variable {d : ℕ} {b : Budget}

def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card

def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card

def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N

def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

def byRank (b : Budget) (rank : State d → ℕ) (m : Counts d) : Counts d :=
  fun i => min (m i) (b.K - ∑ k ∈ Finset.univ.filter (fun k => rank k < rank i), m k)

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

def StationaryOccupation (b : Budget) (law : PMF (Counts d × Counts d)) : Prop :=
  (∀ z ∈ law.support, Feasible b z.1 z.2) ∧
  ∀ m', ∑' l, (law (m',l)).toReal =
    ∑' z, (law z).toReal * D.countStep z.1 z.2 m'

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

def PathLawGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    (∃! ρ, PopulationProcess D π ι ρ) ∧
    ∀ ρ, PopulationProcess D π ι ρ → ∀ n : ℕ,
      (∫ ω, D.reward (ω n).1 (ω n).2 ∂ρ) = D.meanReward π ι n ∧
      ∀ (hist : Past d b) (x : Pop d b) (a : Move b) (y : Pop d b),
        ρ.real {ω | prefixAt n ω = hist ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} =
          ρ.real {ω | prefixAt n ω = hist ∧ (ω n).1 = x} * (π hist x a).toReal * D.step x a y

def CausalPopulation (D : Arm d) (ι : Initial d b) (ρ : Measure (LabeledPath d b)) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ x, ρ.real {ω | (ω 0).1 = x} = (ι x).toReal) ∧
    ∀ n h x a y,
      ρ.real {ω | prefixAt n ω = h ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} =
        ρ.real {ω | prefixAt n ω = h ∧ ω n = (x,a)} * D.step x a y

def BehavioralGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (ι : Initial d b) ρ,
    CausalPopulation D ι ρ ↔ ∃ π, PopulationProcess D π ι ρ ∧
      ∀ n h x a, ρ.real {ω | prefixAt n ω = h ∧ ω n = (x,a)} =
        ρ.real {ω | prefixAt n ω = h ∧ (ω n).1 = x} * (π h x a).toReal

def countReward (D : Arm d) (b : Budget) (m l : Counts d) : ℝ :=
  (∑ i, ∑ a, (groupSize m l i a : ℝ) * D.r a i) / b.N

def CountReductionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ b : Budget,
    (∀ m, ValidCounts b m → ∃ x : Pop d b, counts x = m) ∧
    (∀ x : Pop d b, ∀ l, Feasible b (counts x) l → ∃ a : Move b, activeCounts x a = l) ∧
    (∀ (x : Pop d b) (a : Move b),
      Feasible b (counts x) (activeCounts x a) ∧
      (∑ y, D.step x a y) = 1 ∧ (∀ y, 0 ≤ D.step x a y) ∧
      D.reward x a = countReward D b (counts x) (activeCounts x a) ∧
      ∀ m', (∑ y : Pop d b, if counts y = m' then D.step x a y else 0) =
        D.countStep (counts x) (activeCounts x a) m') ∧
    (∀ m l, Feasible b m l →
      (∑' m', D.countStep m l m') = 1 ∧
      (∀ m', 0 ≤ D.countStep m l m' ∧ (0 < D.countStep m l m' → ValidCounts b m')))

def Respects (rank : State d → ℕ) (π : Policy d b) : Prop :=
  ∀ h x, ∀ a ∈ (π h x).support, ∀ i ∈ a.val, ∀ j, j ∉ a.val → rank (x i) ≤ rank (x j)

def PriorityLawGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (rank : State d → ℕ),
    Function.Injective rank →
    Respects rank (priority rank : Policy d b) ∧ (∃ π, D.Invariant b rank π) ∧
    ∀ π : Policy d b, Respects rank π →
      (∀ h x, ∀ a ∈ (π h x).support, activeCounts x a = byRank b rank (counts x)) ∧
      ∀ ι : Initial d b, Tendsto (D.cesaro π ι) atTop (𝓝 (D.orderValue rank b ι)) ∧
        ∀ n (g : Counts d → ℝ), D.expect π ι n (fun _ x => g (counts x)) =
          D.expect (priority rank) ι n (fun _ x => g (counts x))

def StationaryTransferGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (rank : State d → ℕ),
    Function.Injective rank → ∀ ι : Initial d b, ∃ π : CountLaw d,
      D.Invariant b rank π ∧
      D.orderValue rank b ι = ∫ m, countReward D b m (byRank b rank m) ∂π.toMeasure

def deterministic (f : Pop d b → Move b) : Policy d b := fun _ x => PMF.pure (f x)

def FiniteMDPGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ b : Budget,
    ∃ (f : Pop d b → Move b) (g : Counts d → Counts d),
      (∀ x, activeCounts x (f x) = g (counts x)) ∧
      ∀ ι : Initial d b,
        Tendsto (D.cesaro (deterministic f) ι) atTop (𝓝 (D.hard b ι)) ∧
        (∀ π, D.lower π ι ≤ D.upper π ι ∧ D.upper π ι ≤ D.hard b ι) ∧
        ∃ law, D.StationaryOccupation b law ∧
          D.hard b ι = ∫ z, countReward D b z.1 z.2 ∂law.toMeasure

def RealizeOccupationGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (law : PMF (Counts d × Counts d)),
    D.StationaryOccupation b law →
    ∃ (κ : Counts d → PMF (Counts d)) (π : Policy d b) (ι : Initial d b),
      (∀ h h' x, π h x = π h' x) ∧
      (∀ h x, (π h x).map (activeCounts x) = κ (counts x)) ∧
      ∀ n : ℕ, ∀ g : Counts d → Counts d → ℝ,
        D.expect π ι n (fun h x => ∑ a, (π h x a).toReal * g (counts x) (activeCounts x a)) =
        ∫ z, g z.1 z.2 ∂law.toMeasure

def countEmpirical (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (z : Counts d × Counts d) : ℝ :=
  (∑ k ∈ Finset.range n, D.expect π ι k fun h x =>
    ∑ a, if (counts x, activeCounts x a) = z then (π h x a).toReal else 0) / n

def CountLimitsGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    let converges := fun (k : ℕ → ℕ) (ρ : PMF (Counts d × Counts d)) =>
      ∀ z, Tendsto (fun n => countEmpirical D π ι (k n) z) atTop (𝓝 (ρ z).toReal)
    (∀ k, StrictMono k → ∀ ρ, converges k ρ →
      D.StationaryOccupation b ρ ∧ Tendsto (D.cesaro π ι ∘ k) atTop
        (𝓝 (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure))) ∧
    ∀ r ∈ ({D.lower π ι, D.upper π ι} : Set ℝ), ∃ k ρ, StrictMono k ∧ converges k ρ ∧
      D.StationaryOccupation b ρ ∧ (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure) = r

def QuotaGoal : Prop :=
  (∀ b : Budget, 1 ≤ b.N ∧ 0 < b.alpha ∧ b.alpha < 1 ∧ 0 < b.t ∧
    ∀ q, b.alpha = q + b.t * b.beta q) ∧
  ∀ q : ℝ, 0 < q → q < 1 → ∀ β : ℝ, ∃ B, Approaches q β B ∧
    ∀ᶠ n in atTop, (B n).N = n ∧ |(B n).beta q - β| ≤ (B n).t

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

theorem supportFinite : Whittle.Support.PathLawGoal ∧
  Whittle.Support.BehavioralGoal ∧
  Whittle.Support.CountReductionGoal ∧
  Whittle.Support.PriorityLawGoal ∧
  Whittle.Support.StationaryTransferGoal ∧
  Whittle.Support.FiniteMDPGoal ∧
  Whittle.Support.RealizeOccupationGoal ∧
  Whittle.Support.CountLimitsGoal ∧
  Whittle.Support.QuotaGoal := by
  sorry

end Whittle.Proofs
