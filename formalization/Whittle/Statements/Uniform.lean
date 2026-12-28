/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Counts

/-! # Theorem 2.4 • uniform attraction, invariant tails and loss -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- Theorem 2.4, p. 7. The same two constants precede all integer budgets,
all invariant laws, all radii and all initial laws. The geometric conclusion
is included explicitly to distinguish (2.5) from pointwise attraction. -/
def claim_2_4 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (q : ℝ) (p : V d),
    D.Standard → D.Fixed q p → D.Uniform q p →
    D.Halving q p ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : Budget,
      (∃ π, D.StationaryW b π) ∧
      (∀ π, D.StationaryW b π → ∀ u : ℝ, 0 ≤ u →
        π.toMeasure.real {m | ‖proportions b m - p‖ > C * |b.alpha - q| + u} ≤
          C * Real.exp (-c * b.N * u^2)) ∧
      ∀ ι : Initial d b,
        0 ≤ D.gain b ι ∧ D.gain b ι ≤ D.lossW b ι ∧
        D.lossW b ι ≤ C * (b.t + |b.alpha - q|) ∧
        (b.alpha = q →
          (Regular q p ∨ ∃ j l : State d, l.val = j.val + 1 ∧ atCut q p j ∧
            D.index j = D.index l) →
          D.lossW b ι ≤ C * Real.exp (-c * b.N))

end Whittle
