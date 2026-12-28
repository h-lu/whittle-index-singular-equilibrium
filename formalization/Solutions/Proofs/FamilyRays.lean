/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyDynamics
public import Solutions.Proofs.RayStep

/-! # Positive homogeneity and the deterministic two-step orbit of the boundary family -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary

namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x : V d} {r : ℝ}

theorem f_scaled (C : Cut d) (D : Arm d) (hr : 0 ≤ r) (x : V d) :
    C.f D 0 (r • x) = r • C.f D 0 x := by
  rw [f,f,w_scaled _ hr,drift,drift,map_smul,map_smul,smul_add]

theorem DW_scaled (C : Cut d) (D : Arm d) (ν : ℝ) (hr : 0 ≤ r) (x : V d) :
    C.DW D ν (r • x) = r * C.DW D ν x := by
  have hi (n : ℕ) : (C.f D 0)^[n] (r • x) = r • (C.f D 0)^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,C.f_scaled D hr,Function.iterate_succ_apply']
  rw [DW,DW,← tsum_mul_left]
  exact tsum_congr fun n => by rw [deterministicCosts,deterministicCosts,hi,wCost,wCost,
    w_scaled C hr,dot_smul]

theorem Singular.DW_step (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (ν : ℝ) (hx : x ∈ tangent d) :
    C.DW D ν x = C.wCost D ν 0 x + C.DW D ν (C.f D 0 x) := by
  unfold DW
  rw [(h.ray_sum hS hu ν hx).tsum_eq_zero_add]
  simp only [deterministicCosts,Function.iterate_zero_apply,Function.iterate_succ_apply]

end Cut

namespace Family
variable {lam χ z w : ℝ}

theorem high_mem (z : ℝ) : highDiff z ∈ tangent 3 := by
  rw [mem_tangent]
  norm_num [highDiff,mass,Fin.sum_univ_three]
  ring

theorem high_smul (a z : ℝ) : highDiff (a*z) = a • highDiff z := by
  ext i
  fin_cases i <;> norm_num [highDiff] <;> ring

theorem high_dot (z : ℝ) : dot cut.H (highDiff z) = -z := by
  norm_num [dot,Fin.sum_univ_three,Cut.H,Cut.high,bit,cut,highDiff]

theorem split_allowed (hw : 0 < w) (hz : w < z) :
    splitChange z w ∈ cut.actions 0 (highDiff z) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [splitChange] <;> linarith
  · rw [high_dot]
    norm_num [dot,Fin.sum_univ_three,splitChange,Cut.s,Cut.H,Cut.high,bit,cut,natReal]

theorem high_drift (lam χ z : ℝ) (u : V 3) :
    cut.drift (arm lam χ) (highDiff z) u = highDiff (-a*z - d0 lam*u 1) := by
  ext i
  rw [Cut.drift,PiLp.add_apply,Cut.A_apply,Cut.B_apply,vsum_apply]
  fin_cases i <;> norm_num [Fin.sum_univ_three,Cut.change,Arm.row,cut,
    Cut.high,highDiff,arm,row,a] <;> ring

theorem w_short (hz : 0 ≤ z) : cut.w 0 (highDiff z) = z • e 1 := by
  rw [Cut.w,high_dot,sub_zero,zero_sub,neg_neg,max_eq_right (neg_nonpos.mpr hz),
    max_eq_left hz,zero_smul,zero_add]
  rfl

theorem w_full (hz : 0 ≤ z) : cut.w 0 (highDiff (-z)) = z • e 0 := by
  rw [Cut.w,high_dot,neg_neg,sub_zero,zero_sub,max_eq_left hz,max_eq_right (neg_nonpos.mpr hz),
    zero_smul,add_zero]
  rfl

theorem f_short (lam χ : ℝ) (hz : 0 ≤ z) :
    cut.f (arm lam χ) 0 (highDiff z) = highDiff (-lam*z) := by
  rw [Cut.f,w_short hz,high_drift]
  norm_num [e_apply,d0]
  congr 1
  ring

theorem f_full (lam χ : ℝ) (hz : 0 ≤ z) :
    cut.f (arm lam χ) 0 (highDiff (-z)) = highDiff (a*z) := by
  rw [Cut.f,w_full hz,high_drift]
  norm_num [e_apply]

theorem parameters.f_twice (h : parameters lam χ) (hz : 0 ≤ z) :
    (cut.f (arm lam χ) 0)^[2] (highDiff z) = highDiff (a*lam*z) := by
  rw [Function.iterate_succ_apply,Function.iterate_one,f_short _ _ hz,neg_mul,
    f_full _ _ (mul_nonneg h.lam_pos.le hz),mul_assoc]

end Family
end Whittle
