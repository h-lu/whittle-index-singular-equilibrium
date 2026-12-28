/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogDynamics

/-! # The Jordan identities with the actual current middle cell -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {m : V 4} {r : ℝ} {x : Pop 4 b}

@[simp] theorem xy_zero (m : V 4) : xy m 0 = shortage m := rfl
@[simp] theorem xy_one (m : V 4) : xy m 1 = m 1 + m 2 - 1/12 := rfl
@[simp] theorem predictor_zero (m : V 4) :
    predictor m 0 = 3/4 * xy m 0 - 3/16 * xy m 1 + 3/4 * middle m := rfl
@[simp] theorem predictor_one (m : V 4) :
    predictor m 1 = 3/4 * xy m 1 + 3/4 * middle m := rfl

theorem xy_split (hm : simplex m) (hd : discrepancy m = 0) : xy (map m) = predictor m := by
  rw [map_xy _ hm,hd,zero_smul,add_zero]

theorem jordan_det (hm : simplex m) (hd : discrepancy m = 0)
    (hx : 0 ≤ shortage m) (hx' : shortage m ≤ m 1) :
    xy (map m) 0 = 9/8 * shortage m + jordan (xy m) ∧
    jordan (xy (map m)) = 9/8 * jordan (xy m) := by
  simp only [xy_split hm hd,jordan,predictor_zero,predictor_one,xy_zero,
    middle,max_eq_left hx,min_eq_left hx']
  constructor <;> ring

theorem scaled_zero (x : Pop 4 b) : scaled x 0 = b.t⁻¹ * shortage (comp x) := rfl

theorem scaled_nonneg : 0 ≤ scaled x 0 ↔ 0 ≤ shortage (comp x) := by
  rw [scaled_zero,mul_nonneg_iff_of_pos_left (inv_pos.mpr b.t_pos)]

theorem before_hit (hn : ¬hit r x) (hx : 0 ≤ scaled x 0) :
    middle (comp x) = shortage (comp x) := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  rw [middle,max_eq_left (scaled_nonneg.mp hx),min_eq_left
    (le_trans (le_of_not_ge h₁) (le_of_not_gt h₂))]

theorem jordan_step (hn : ¬hit r x) (hx : 0 ≤ scaled x 0) (y : Pop 4 b) :
    scaled y 0 = 9/8 * scaled x 0 + jordan (scaled x) + error x y 0 ∧
      jordan (scaled y) = 9/8 * jordan (scaled x) + jordan (error x y) := by
  simp only [jordan,scaled,error,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,
    predictor_zero,predictor_one,xy_zero,before_hit hn hx]
  constructor <;> ring

end LogArm

theorem Proofs.jordan : JordanGoal :=
  ⟨fun _ hm hd hx hx' => LogArm.jordan_det hm hd hx hx',
    fun _ _ _ _ _ _ y hn hx => LogArm.jordan_step hn hx y⟩

end Whittle
