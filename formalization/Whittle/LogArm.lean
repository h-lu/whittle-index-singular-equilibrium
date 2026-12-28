/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Counts

/-! # Positive rational counterexample, including the alternative policy (§3) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace LogArm

/-- Equation (3.2). The middle group is split with probabilities 1/8 and 7/8. -/
def split (a b c : ℝ) : State 4 → ℝ := ![a, b/8, 7*b/8, c]
def passive : Mat 4 := Matrix.of ![
  split (37/48) (1/48) (10/48), split (13/16) (1/16) (2/16),
  split (41/336) (293/336) (2/336), split (1/48) (1/48) (46/48)]

def arm : Arm 4 where
  P a := if a then Matrix.of (fun i => if i = 1 then split (1/16) (13/16) (2/16)
    else passive i) else passive
  r a := if a then ![1, 3/4, -1, -2] else 0

def cut : Cut 4 := ⟨7/48, vec ![7/48, 1/96, 7/96, 37/48], 0, 1⟩

/-- State-to-rank vector for the alternative list 1,3,4,2. -/
def other : State 4 → ℕ := ![0, 3, 1, 2]
def altLoss (b : Budget) (ι : Initial 4 b) : ℝ :=
  arm.relaxed b.alpha - arm.orderValue other b ι

def lattice (b : Budget) : Prop := 48 ∣ b.N ∧ 48 * b.K = 7 * b.N
def invLog (b : Budget) : ℝ := (Real.log b.N)⁻¹
def shortage (x : V 4) : ℝ := cut.q - x 0

/-- Stationary excursion lower bound and mean shortage upper bound.
The re-ordered count chain remains at the root-N scale. -/
def excursions : Prop :=
  ∃ r c C : ℝ, 0 < r ∧ r < 1/768 ∧ 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ,
  ∀ b : Budget, n₀ ≤ b.N → lattice b →
    (∃ π, arm.StationaryW b π) ∧ (∃ π, arm.Invariant b other π) ∧
    (∀ π, arm.StationaryW b π →
      c * invLog b ≤ π.toMeasure.real {m | r ≤ shortage (proportions b m)} ∧
      (∫ m, max (shortage (proportions b m)) 0 ∂π.toMeasure) ≤ C * invLog b) ∧
    (∀ π, arm.Invariant b other π →
      (∫ m, ‖proportions b m - cut.p‖ ∂π.toMeasure) ≤ C * b.t)
end LogArm

end Whittle
