/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Finite
public import Whittle.Gaussian

/-! # Open obligations for optimal actions and the one-arm relaxation (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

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

/-- Full communication and no common return-time divisor larger than one.
The equivalence is for each one-arm rule and is independent of the population. -/
def RecurrenceGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  (D.Recurrent ↔ ∀ f, let P := D.transition f
    (∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (P^n) i j) ∧
    ∀ i, ∀ l : ℕ, (∀ n : ℕ, 0 < n → 0 < (P^n) i i → l ∣ n) → l = 1)

/-- The normalized Bellman pair is unique. Each rule has a closed convex price
set with affine gain and bias there. Empty and unbounded intervals are allowed. -/
def BellmanGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  Continuous D.gh ∧
  (∀ f, IsClosed {ν | D.optimalRule ν f} ∧ Convex ℝ {ν | D.optimalRule ν f} ∧
    ∃ a b : ℝ × V d, ∀ ν, D.optimalRule ν f → D.gh ν = ν • a + b) ∧
  ∀ ν : ℝ, (∃! z, D.Bellman ν z) ∧ D.Bellman ν (D.gh ν) ∧
    (∃ f, D.optimalRule ν f) ∧
    ∀ i a, 0 ≤ D.slack ν i a ∧ (D.slack ν i a = 0 ↔ D.optimalAction ν i a) ∧
      (D.optimalAction ν i a ↔ ∃ f, D.optimalRule ν f ∧ f i = a)

/-- Identification with the actual charged reward criterion. -/
def ChargedGainGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  ∀ ν, (∀ π x, (∃! ρ, OneLaw D π x ρ) ∧ ∀ ρ, OneLaw D π x ρ →
    limsup (oneAverage D ν ρ) atTop ≤ (D.gh ν).1) ∧
  ∀ f, D.optimalRule ν f ↔ ∀ x ρ, OneLaw D (fun _ i => PMF.pure (f i)) x ρ →
    Tendsto (oneAverage D ν ρ) atTop (𝓝 (D.gh ν).1)

def ruleEquation (D : Arm d) (ν : ℝ) (f : Rule d) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i)

/-- Gain change when only row i switches from passive to active (§§3.1, 6.3).
Neither of the two rules is assumed optimal. The multiplier is the new mass. -/
def RowChangeGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent →
  ∀ ν f, (∃! p, simplex p ∧ linear (D.transition f).transpose p = p) ∧
    (∃! z, ruleEquation D ν f z) ∧
    ∀ i, f i = false → let g := Function.update f i true
      ∀ p, simplex p → linear (D.transition g).transpose p = p →
      ∀ z z', ruleEquation D ν f z → ruleEquation D ν g z' →
        0 < p i ∧ z'.1 - z.1 =
          p i * (D.charged ν z.2 i true - D.charged ν z.2 i false)

/-- An additional active tie above the index violates the stronger convention. -/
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

/-- The stationary randomization realizes the time-average constraint almost
surely from each start, on one arm and for a finite independent product. -/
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

/-- The conditional split of the low cells, before the new action. This formulation
tests a specified low cell and allows other low cells as well. -/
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
