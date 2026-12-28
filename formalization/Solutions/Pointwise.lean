/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.LogArm
public import Solutions.Proofs.LogRates

/-! # Theorem 3.1 • deterministic convergence and stochastic logarithmic losses -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open LogArm

/-- Theorem 3.1, pp. 8–11. This is the explicit witness of the existential
claim. No index, fixed point, instability or rate is assumed. -/
theorem theorem_3_1 :
  arm.Standard ∧ arm.PositiveRational ∧ arm.Nested ∧ arm.index = ![1, 0, -1, -natReal 2] ∧
  cut.Singular arm ∧ arm.relaxed cut.q = cut.q ∧
  arm.Pointwise cut.q cut.p ∧ ¬arm.Stable cut.q cut.p ∧ ¬arm.Uniform cut.q cut.p ∧
  excursions ∧
  TwoSided lattice invLog arm.lossW ∧ TwoSided lattice Budget.t arm.lossOpt ∧
  TwoSided lattice invLog arm.gain ∧ TwoSided lattice Budget.t altLoss := by
  exact ⟨standard,rational,nested,indices,singular,relaxed,pointwise,unstable,not_uniform,
    all_excursions,w_rate,opt_rates.1,gain_rate,opt_rates.2⟩

end Whittle
