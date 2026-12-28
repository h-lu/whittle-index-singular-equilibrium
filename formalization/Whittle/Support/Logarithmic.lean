/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Fluid
public import Whittle.LogArm

/-! # Open obligations for the unstable four-state cut (§3) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Logarithmic
open LogArm

def advantage (ν : ℝ) : ℝ :=
  3/4 - ν - 3/4 * max (1-ν) 0 + 21/8 * max (-1-ν) 0 - 9/4 * max (-2-ν) 0

/-- The single changed row is paper state 2, Lean index 1. -/
def PriceWitnessGoal : Prop :=
  let z : V 4 := (1/8 : ℝ) • vec ![-6,3,21,-18]
  mass z = 0 ∧ linear (1 - passive).transpose z = arm.row 1 true - arm.row 1 false ∧
    StrictAnti advantage ∧ advantage 0 = 0 ∧ ∀ ν,
      let f : Rule 4 := fun i => decide (i ≠ 1 ∧ ν < arm.r true i)
      ∀ w, ruleEquation arm ν f w →
        arm.charged ν w.2 1 true - arm.charged ν w.2 1 false = advantage ν

def xy (m : V 4) : V 2 := vec ![shortage m, m 1 + m 2 - 1/12]
def middle (m : V 4) : ℝ := min (max (shortage m) 0) (m 1)
def discrepancy (m : V 4) : ℝ := m 1 - (m 1 + m 2)/8
def predictor (m : V 4) : V 2 :=
  vec ![3/4 * xy m 0 - 3/16 * xy m 1 + 3/4 * middle m, 3/4 * xy m 1 + 3/4 * middle m]
def ray (k : ℕ) : V 4 := cut.p + ((8/9 : ℝ)^k / 72) • vec ![-1, 1/4, 7/4, -1]

def OrbitGoal : Prop :=
  (∀ m, simplex m →
    max (shortage m) 0 / 4 ≤ cut.q - arm.priorityReward cut.q m ∧
    cut.q - arm.priorityReward cut.q m ≤ 3 * max (shortage m) 0 ∧
    discrepancy (arm.fluid cut.q m) = 0 ∧
    xy (arm.fluid cut.q m) = predictor m + discrepancy m • vec ![-29/42, -17/21]) ∧
  (∀ k, simplex (ray k) ∧ (arm.fluid cut.q)^[k] (ray k) = ray 0 ∧
    shortage ((arm.fluid cut.q)^[k] (ray k)) = 1/72) ∧
  Tendsto ray atTop (𝓝 cut.p) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ m, simplex m →
    Summable (fun n : ℕ => ‖(arm.fluid cut.q)^[n] m - cut.p‖) ∧
    (∑' n : ℕ, ‖(arm.fluid cut.q)^[n] m - cut.p‖) ≤ C

variable {b : Budget}
abbrev Groups (b : Budget) := Fin b.N → State 3
def group : State 4 → State 3 := ![0,1,1,2]
def splitProb (g : Groups b) (x : Pop 4 b) : ℝ :=
  ∏ l, if group (x l) = g l then ![1,1/8,7/8,1] (x l) else 0
def comp (x : Pop 4 b) := proportions b (counts x)

def groupEvent (n : ℕ) (h : Past 4 b) (g : Groups b) : Set (LabeledPath 4 b) :=
  {ω | prefixAt n ω = h ∧ group ∘ (ω n).1 = g}

/-- This fixes the conditioning information in (3.7)–(3.8). The exact split
holds even at arbitrary allocations in the preceding epoch. -/
def SplitGoal : Prop :=
  ∀ (b : Budget) (π : Policy 4 b) (ι : Initial 4 b) ρ, PopulationProcess arm π ι ρ →
    ∀ n : ℕ, 1 ≤ n → ∀ h g, (∑ x, splitProb g x) = 1 ∧
      ∀ x, ρ.real (groupEvent n h g ∩ {ω | (ω n).1 = x}) =
        ρ.real (groupEvent n h g) * splitProb g x

def error (x y : Pop 4 b) : V 2 := b.t⁻¹ • (xy (comp y) - predictor (comp x))
def groupExpectation (g : Groups b) (f : V 2 → ℝ) : ℝ :=
  ∑ x, splitProb g x * ∑ y, arm.step x (topK Fin.val x) y * f (error x y)

open Classical in
def ForcingGoal : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ b : Budget, lattice b → ∀ g : Groups b,
    groupExpectation g (fun ξ => ‖ξ‖^2) ≤ C) ∧
  ∀ z : V 2, ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget,
    n₀ ≤ b.N → lattice b → ∀ g : Groups b,
      c ≤ groupExpectation g (fun ξ => if ξ ∈ Metric.ball z r then 1 else 0)

def hit (r : ℝ) (x : Pop 4 b) : Prop := r ≤ shortage (comp x) ∨ comp x 1 < r

/-- Lemma 3.2 as a joint probability inequality on each atom. Zero-probability
histories require no division. Both endpoints of the interval are included. -/
def Lemma_3_2 : Prop := ∀ r : ℝ, 0 < r → r < 1/768 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b →
    ∀ (ι : Initial 4 b) ρ, PopulationProcess arm wip ι ρ → ∀ n : ℕ, 1 ≤ n →
      ∀ h g, c * ρ.real (groupEvent n h g) ≤
        ρ.real (groupEvent n h g ∩
          {ω | ∃ k : ℕ, k ≤ ⌈C * Real.log b.N⌉₊ ∧ hit r (ω (n+k)).1})

def ExcursionComparisonGoal : Prop :=
  (∃ L C : ℝ, 1 < L ∧ 0 < C ∧ ∀ b : Budget, lattice b → ∀ (x : Pop 4 b) (n : ℕ),
    arm.run wip (fun _ y => ‖comp y - (arm.fluid cut.q)^[n] (comp x)‖) n [] x ≤
      C * L^n * b.t) ∧
  ∀ r : ℝ, 0 < r → r < 1/768 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : Budget,
    lattice b → ∀ (x : Pop 4 b) (a : Move b),
      (∑ y, arm.step x a y * |shortage (comp y)|) ≥ c * b.t ∧
      (∑ y, if comp y 1 < r ∨ 1 - cut.q < comp y 1 then arm.step x a y else 0) ≤
        C * Real.exp (-c * b.N)

def AlternativeGoal : Prop :=
  cut.Strict arm (1/2) ∧ Function.Injective other ∧
  ∀ b : Budget, lattice b → ∀ m, ValidCounts b m →
    (0 < byRank b other m 1 ↔ 1 - cut.q < proportions b m 1) ∧
    cut.q - countReward arm b m (byRank b other m) ≤ 3 * max (shortage (proportions b m)) 0

def passiveMap (v : V 2) : V 2 := vec ![3/4 * v 0 - 3/16 * v 1, 3/4 * v 1]
def jordan (v : V 2) : ℝ := 3/8 * v 0 - 3/16 * v 1
def infinityNorm (v : V 2) : ℝ := max |v 0| |v 1|
def scaled (x : Pop 4 b) : V 2 := b.t⁻¹ • xy (comp x)

/-- (3.5) and (3.9). The innovation uses the actual current middle split. -/
def JordanGoal : Prop :=
  (∀ m, simplex m → discrepancy m = 0 → 0 ≤ shortage m → shortage m ≤ m 1 →
    let y := xy (arm.fluid cut.q m)
    y 0 = 9/8 * shortage m + jordan (xy m) ∧ jordan y = 9/8 * jordan (xy m)) ∧
  ∀ (b : Budget), lattice b → ∀ r : ℝ, 0 < r → r < 1/768 →
    ∀ x y : Pop 4 b, ¬hit r x → 0 ≤ scaled x 0 →
      scaled y 0 = 9/8 * scaled x 0 + jordan (scaled x) + error x y 0 ∧
      jordan (scaled y) = 9/8 * jordan (scaled x) + jordan (error x y)

def entry (L : ℝ) (v : V 2) : Prop :=
  infinityNorm v ≤ 2*L ∨ (0 ≤ v 0 ∧ 0 ≤ jordan v)

/-- (3.10). For negative X the deterministic return time is computed from
the group observation. The event can also end with a hit in the hidden split. -/
def EntryGoal : Prop :=
  ∀ r : ℝ, 0 < r → r < 1/768 → ∃ L M : ℝ, 0 < L ∧ 0 < M ∧
    ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b → ∀ (ι : Initial 4 b) ρ,
      PopulationProcess arm wip ι ρ → ∀ n : ℕ, 1 ≤ n → ∀ h g (x : Pop 4 b),
        group ∘ x = g → scaled x 0 < 0 →
        ∃ m : ℕ, IsLeast {j | infinityNorm (passiveMap^[j] (scaled x)) ≤ L} m ∧
          m ≤ ⌈M * Real.log b.N⌉₊ ∧
          ρ.real (groupEvent n h g) / 2 ≤ ρ.real (groupEvent n h g ∩
            {ω | ∃ j ≤ m, hit r (ω (n+j)).1 ∨ entry L (scaled (ω (n+j)).1)})

end Support.Logarithmic

end Whittle
