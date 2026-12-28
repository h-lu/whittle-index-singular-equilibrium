/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Variance
public import Solutions.Proofs.VarianceLimit

/-! # Theorem 8.1 • a strict variance-driven improvement -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Whittle

open Variance

/-- Theorem 8.1 (p. 30). The index of paper state 4 is -25/22.
The additional tie at zero is substantive, although all four indices differ. -/
theorem theorem_8_1 :
  arm.Standard ∧ arm.PositiveRational ∧ arm.index = ![1, 0, -1, -ratio 25 22] ∧
  ¬arm.Nested ∧ arm.optimalAction 0 fourth true ∧ arm.optimalAction 0 fourth false ∧
  arm.optimalAction (-ratio 1 2) fourth false ∧ ¬arm.optimalAction (-ratio 1 2) fourth true ∧
  cut.Singular arm ∧ arm.Uniform cut.q cut.p ∧ cut.Rank arm ∧
  (∀ ν ∈ Set.Ioo (0 : ℝ) 1, cut.Strict arm ν) ∧
  d1 * (pC - pB) = ratio 1 80 ∧
  (∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∃ n₀ : ℕ,
    ∀ b : Budget, n₀ ≤ b.N → window cut.q R b → ∀ ι,
      0 ≤ arm.hard b ι - arm.orderValue other b ι ∧
      arm.hard b ι - arm.orderValue other b ι ≤ M * Real.exp (-c * b.N)) ∧
  (∀ β : ℝ, invariant β (mu β) ∧ (∀ μ, invariant β μ → μ = mu β) ∧
    (∀ z, Summable (series β z)) ∧
    (∀ m, Integrable (fun g => bias β (m + sigma * g)) normal) ∧
    ContDiff ℝ ∞ (H β) ∧ Integrable (integrand β) (mu β) ∧ 0 < coefficient β ∧
    ∀ B : ℕ → Budget, Approaches cut.q β B → ∀ ι : (n : ℕ) → Initial 4 (B n),
      Tendsto (fun n => (B n).N * arm.gain (B n) (ι n)) atTop (𝓝 (coefficient β))) ∧
  OnWindows cut.q (fun b => (b.N : ℝ)⁻¹) arm.gain ∧
  OnWindows cut.q Budget.t arm.lossW ∧ OnWindows cut.q Budget.t arm.lossOpt := by
  refine ⟨standard,rational,?_,not_nested,zero_tie.1,zero_tie.2,half.1,half.2,
    singular,uniform,rank,strict,factor,alternative,?_,gain_windows,loss_windows⟩
  · rw [indices]
    norm_num [prices,ratio,natReal,neg_div]
  intro β
  exact ⟨mu_invariant β,fun _ hμ => invariant_unique hμ (mu_invariant β),series_sum β,
    (bias_lip β).scaled,H_diff β,integrand_int β,coefficient_pos β,scaled_limit β⟩

end Whittle
