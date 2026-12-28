/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Reset
public import Solutions.Proofs.ResetPolicy
public import Solutions.Proofs.ResetLimit

/-! # Supporting proposition • the two-state benchmark -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Reset

/-- Page 1 and Table 1. The gain is identically zero, even off the cut.
At the cut the loss contains the standard deviation factor one half. -/
theorem theorem_reset :
  arm.Standard ∧ arm.index = ![1, 0] ∧ cut.Singular arm ∧ arm.relaxed cut.q = ratio 1 2 ∧
  (∀ b : Budget, ∀ ι, arm.gain b ι = 0 ∧
    (b.alpha = cut.q → arm.lossW b ι = shortfall b ∧ arm.lossOpt b ι = shortfall b)) ∧
  (∀ B : ℕ → Budget, Tendsto (fun n => (B n).N) atTop atTop →
    (∀ n, (B n).alpha = cut.q) →
      Tendsto (fun n => Real.sqrt (B n).N * shortfall (B n)) atTop
        (𝓝 (1 / Real.sqrt (natReal 8 * Real.pi)))) ∧
  ratio 1 2 * (∫ g, max g 0 ∂gaussianReal 0 1) = 1 / Real.sqrt (natReal 8 * Real.pi) := by
  exact ⟨standard, indices, singular, value, losses, scaled_limit, gaussian_part⟩

end Whittle
