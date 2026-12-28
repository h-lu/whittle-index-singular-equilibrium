/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogSplitMoment

/-! # Uniform excitation under every current group observation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support Support.Logarithmic
namespace LogArm
variable {b : Budget}

theorem noise_sq (x : Pop 4 b) (a : Move b) :
    ∑ y, arm.step x a y * ‖noise (rows x a) univ y‖^2 ≤ 8 := by
  refine (noise_second (rows_ok x a) univ).trans_eq ?_
  rw [card_univ,Fintype.card_fin,mul_div_cancel_right₀ _ b.N_real.ne']

theorem error_sq (hb : lattice b) (x : Pop 4 b) :
    ∑ y, arm.step x (topK Fin.val x) y * ‖error x y‖^2 ≤ 16 + 2 * ‖residual x‖^2 := by
  let a := topK Fin.val x
  have h (y) : ‖error x y‖^2 ≤ 2*‖noise (rows x a) univ y‖^2 + 2*‖residual x‖^2 := by
    rw [error_eq hb]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    change (‖noise (rows x a) univ y‖ + ‖residual x‖)^2 ≤ _
    nlinarith [sq_nonneg (‖noise (rows x a) univ y‖ - ‖residual x‖)]
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y)
    (Arm.step_nonneg stochastic x a y))).trans ?_
  simp only [mul_add,sum_add_distrib,Arm.step_const stochastic,
    mul_left_comm (arm.step x a _) 2,← mul_sum]
  linarith [noise_sq x a]

theorem group_sq (hb : lattice b) (g : Groups b) :
    groupExpectation g (fun ξ => ‖ξ‖^2) ≤ 20 := by
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (error_sq hb x) (split_nonneg g x)).trans ?_
  simp only [mul_add,sum_add_distrib,mul_left_comm (splitProb _ _) 2,← mul_sum]
  rw [← sum_mul,split_total]
  linarith [residual_sq g]

theorem group_small (z : V 2) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b → ∀ g : Groups b,
      c ≤ groupExpectation g (fun ξ => indR (ξ ∈ Metric.ball z r)) := by
  obtain ⟨c,hc,n₀,H⟩ := noise_small r (‖z‖+2) hr (by positivity)
  refine ⟨1/2*c,by positivity,n₀,?_⟩
  intro b hn hb g
  have ht : 1/2 ≤ ∑ x, splitProb g x * indR (‖residual x‖ < 2) :=
    half_norm (split_nonneg g) (split_total g) (by norm_num) ((residual_sq g).trans (by norm_num))
  refine lower (split_nonneg g) hc.le (fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (Arm.step_nonneg stochastic ..) (indR_nn _)) ht ?_
  intro x hx
  let a := topK Fin.val x
  refine (H b hn x a (z - residual x)
    ((norm_sub_le _ _).trans (add_le_add le_rfl hx.le))).trans_eq ?_
  apply sum_congr rfl
  intro y _
  simp only [Metric.mem_ball,dist_eq_norm,error_eq hb,
    show topK Fin.val x = a from rfl,
    show noise (rows x a) univ y - (z - residual x) =
      noise (rows x a) univ y + residual x - z by abel]

end LogArm

theorem Proofs.forcing : ForcingGoal :=
  ⟨⟨20,by norm_num,fun _ hb => LogArm.group_sq hb⟩,LogArm.group_small⟩

end Whittle
