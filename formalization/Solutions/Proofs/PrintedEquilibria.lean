/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedRows

/-! # Two singular cuts and a regular fixed point at the printed two-fifths quota -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Printed

def regularPoint : V 3 := vec ![25975936450417037/64939851224991110,
  11794931678246251/32469925612495555,15374051418081571/64939851224991110]

theorem before_one (m : V 3) : before m 1 = m 0 := by
  rw [before_adj (i := 0) _ rfl,through_eq,before_first _ rfl,zero_add]

theorem middle_fixed (t : Bool) (m : V 3) (q : ℝ) (hm : simplex m)
    (ha : m 0 ≤ q) (hb : q ≤ m 0 + m 1) :
    (arm t).fluid q m = linear ((arm t).transition (Arm.below 1)).transpose m +
      (q-m 0) • (arm t).activeShift 1 := by
  have hs : Straddles q m 1 := by rwa [Straddles,through_eq,before_one,and_iff_right ha]
  rw [Arm.fluid_piece _ hm hs,before_one]

set_option maxHeartbeats 600000 in
theorem singular (t : Bool) : (cut t).Singular (arm t) := by
  have hm : simplex (cut t).p := by
    constructor
    · intro i
      cases t <;> fin_cases i <;> norm_num [cut]
    · cases t <;> norm_num [mass,Fin.sum_univ_three,cut]
  have hp : 0 < (cut t).q ∧ (cut t).q < 1 := by cases t <;> norm_num [cut]
  refine ⟨⟨hp.1,hp.2,hm,?_⟩,by rw [cut_ell,cut_j]; rfl,?_⟩
  · rw [middle_fixed _ _ _ hm (cut_level t).le
      (by rw [cut_level]; exact le_add_of_nonneg_right (hm.1 _)),cut_level,
      sub_self,zero_smul,add_zero]
    ext i
    simp only [linear_transpose_apply,Fin.sum_univ_three,Arm.transition_apply,entry]
    cases t <;> fin_cases i <;> norm_num [Arm.below,cut,active,passive]
  · change through _ _ = _
    rw [cut_j,through_eq,before_first _ rfl,zero_add,cut_level]

theorem regular : (arm false).Fixed (2/5) regularPoint ∧ Regular (2/5) regularPoint := by
  have hm : simplex regularPoint := by
    constructor
    · intro i; fin_cases i <;> norm_num [regularPoint]
    · norm_num [mass,Fin.sum_univ_three,regularPoint]
  have ha : regularPoint 0 < 2/5 := by norm_num [regularPoint]
  have hb : 2/5 < regularPoint 0 + regularPoint 1 := by norm_num [regularPoint]
  refine ⟨⟨by norm_num,by norm_num,hm,?_⟩,?_⟩
  · rw [middle_fixed _ _ _ hm ha.le hb.le]
    ext i
    simp only [linear_transpose_apply,Fin.sum_univ_three,Arm.transition_apply,Arm.activeShift,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,Arm.row_apply,entry]
    fin_cases i <;> norm_num [regularPoint,Arm.below,active,passive]
  · rintro ⟨j,hj⟩
    change through regularPoint j = 2/5 at hj
    fin_cases j
    · rw [through_eq,before_first _ rfl,zero_add] at hj
      exact ha.ne hj
    · change through regularPoint 1 = 2/5 at hj
      rw [through_eq,before_one] at hj
      exact hb.ne' hj
    · rw [through_last hm rfl] at hj
      norm_num at hj

end Printed
end Whittle
