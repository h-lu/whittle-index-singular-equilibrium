/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Population

/-! # The finite count transition and stationary occupations (§§2,4) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

abbrev Counts (d : ℕ) := State d → ℕ
abbrev CountLaw (d : ℕ) := PMF (Counts d)
variable {d : ℕ} {b : Budget}

def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card
def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card
def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N
def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N
def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

def byRank (b : Budget) (rank : State d → ℕ) (m : Counts d) : Counts d :=
  fun i => min (m i) (b.K - ∑ k ∈ Finset.univ.filter (fun k => rank k < rank i), m k)
def wCounts (b : Budget) (m : Counts d) : Counts d := byRank b Fin.val m

/-- Separate independent categorical trials for each state and action.
Aggregating the destinations gives a convolution of multinomial counts. -/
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

/-- Fixed-point equation for the actual finite Markov chain on counts. The support
restriction leaves a finite sum, even if there is more than one closed class. -/
def Invariant (b : Budget) (rank : State d → ℕ) (π : CountLaw d) : Prop :=
  (∀ m ∈ π.support, ValidCounts b m) ∧
  ∀ m', (π m').toReal = ∑' m, (π m).toReal * D.countStep m (byRank b rank m) m'

def StationaryW (b : Budget) (π : CountLaw d) : Prop := D.Invariant b Fin.val π

def StationaryOccupation (b : Budget) (law : PMF (Counts d × Counts d)) : Prop :=
  (∀ z ∈ law.support, Feasible b z.1 z.2) ∧
  ∀ m', ∑' l, (law (m',l)).toReal =
    ∑' z, (law z).toReal * D.countStep z.1 z.2 m'
end Arm

end Whittle
