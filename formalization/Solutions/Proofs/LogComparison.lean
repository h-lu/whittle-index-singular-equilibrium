/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogShortage

/-! # Uniform comparison of excursions with labeled trajectories -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Real Support Support.Logarithmic Concentration
namespace LogArm
variable {b : Budget}

theorem middle_center (x : Pop 4 b) (a : Move b) :
    1/384 ≤ center arm x a 1 ∧ center arm x a 1 ≤ 1/8 := by
  rw [center_coord stochastic,le_div_iff₀ b.N_real,div_le_iff₀ b.N_real]
  constructor
  · refine le_trans ?_ (sum_le_sum fun i _ => (middle_bounds (act a i) (x i)).1)
    simp [mul_comm]
  · refine (sum_le_sum fun i _ => (middle_bounds (act a i) (x i)).2).trans ?_
    simp [mul_comm]

def rareRate := rate 4 * (1/768)^2

theorem rare_pos : 0 < rareRate := mul_pos (rate_pos (by decide)) (by norm_num)

theorem middle_tail {r : ℝ} (hr : r < 1/768) (x : Pop 4 b) (a : Move b) :
    (∑ y, if comp y 1 < r ∨ 1 - cut.q < comp y 1 then arm.step x a y else 0) ≤
      bound 4 * exp (-rareRate * b.N) := by
  refine step_tail stochastic x a _ (by norm_num : (0:ℝ) ≤ 1/768) ?_
  intro y hy
  refine le_trans ?_ (abs_coord (state y - center arm x a) 1)
  change 1/768 ≤ |comp y 1 - center arm x a 1|
  obtain ⟨hl,hu⟩ := middle_center x a
  rcases hy with hy|hy
  · exact le_abs.mpr (.inr (by linarith))
  · exact le_abs.mpr (.inl (by linarith [q_eq]))

theorem track_lattice :
    ∃ L C : ℝ, 1 < L ∧ 0 < C ∧ ∀ b : Budget, lattice b → ∀ (x : Pop 4 b) (n : ℕ),
    arm.run wip (fun _ y => ‖comp y - (arm.fluid cut.q)^[n] (comp x)‖) n [] x ≤
      C * L^n * b.t := by
  obtain ⟨L,hL⟩ := arm.lip
  refine ⟨1+L,meanBound 4,lt_add_of_pos_right _ hL.1,meanBound_pos (by decide),?_⟩
  intro b hb x n
  rw [← hb.alpha]
  exact track stochastic hL x n

end LogArm

open LogArm in
theorem Proofs.excursionComparison : ExcursionComparisonGoal := by
  refine ⟨track_lattice,?_⟩
  intro r _ hr
  obtain ⟨c,hc,h⟩ := all_shortage
  refine ⟨min c rareRate,bound 4,lt_min hc rare_pos,bound_pos (by decide),?_⟩
  intro b _ x a
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) b.t_pos.le).trans (h b x a),
    (middle_tail hr x a).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) b.N_real.le)) (bound_pos (by decide : 0 < 4)).le

end Whittle
