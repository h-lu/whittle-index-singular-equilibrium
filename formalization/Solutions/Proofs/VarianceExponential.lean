/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceOrder
public import Solutions.Proofs.VarianceReset
public import Solutions.Proofs.ChangeMass

/-! # Exponential per-arm optimality of the alternative order against all randomized strategies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem stage_slack (b : Budget) : arm.IsSlack 0 (stage (b := b)) := by
  intro x a
  rw [singular.slack_cost standard zero_price,zero_cost]
  simp [dot,Fin.sum_univ_four,Cut.changed,Cut.high,cut,fraction,groupSize,executed,stage]
  ring

theorem total_value {b : Budget} (π : Policy 4 b) (ι : Initial 4 b) :
    liminf (total π ι) atTop = b.N * ((arm.gh 0).1 - arm.upper π ι) := by
  have h := (stage_slack b).limit stochastic π ι
  rw [zero_mul,add_zero] at h
  exact h

theorem alternative (R : ℝ) (hR : 0 < R) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window cut.q R b →
      ∀ ι, 0 ≤ arm.hard b ι - arm.orderValue other b ι ∧
        arm.hard b ι - arm.orderValue other b ι ≤ M * Real.exp (-c * b.N) := by
  obtain ⟨c,M,hc,hM,ho⟩ := Proofs.order.2 R hR
  refine ⟨c,M,hc,hM,0,fun b _ hw ι =>
    ⟨sub_nonneg.mpr (Arm.upper_le_hard stochastic (priority other) ι),?_⟩⟩
  have ht := (liminf_le_limsup (total_bounded (priority other) ι).1
    (total_bounded (priority other) ι).2).trans (ho b hw ι).1
  rw [total_value] at ht
  rw [Arm.orderValue,sub_le_iff_le_add,Arm.hard]
  let : Nonempty (Policy 4 b) := ⟨wip⟩
  apply ciSup_le
  intro π
  have hl := Support.Coins.lower π ι
  rw [total_value] at hl
  apply (mul_le_mul_iff_right₀ b.N_real).mp
  linarith only [ht,hl]

end Variance
end Whittle
