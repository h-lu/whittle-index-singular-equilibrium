/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Gaussian

/-! # Column, row and inner product coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ}
@[simp] theorem vec_apply (f : State d → ℝ) (i : State d) : vec f i = f i := rfl
@[simp] theorem vec_ofLp (x : V d) : vec x.ofLp = x := rfl
@[simp] theorem ofLp_vec (f : State d → ℝ) : (vec f).ofLp = f := rfl

theorem vec_continuous : Continuous (vec (d := d)) :=
  PiLp.continuous_toLp _ (fun _ => ℝ)

theorem coord_continuous (i : State d) : Continuous (fun x : V d => x i) :=
  PiLp.continuous_apply _ _ _

theorem abs_coord (x : V d) (i : State d) : |x i| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)

theorem vsum_apply {ι : Type*} (s : Finset ι) (f : ι → V d) (i : State d) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f s

theorem linear_apply (S : Mat d) (x : V d) (i : State d) :
    linear S x i = ∑ j, S i j * x j := rfl

theorem linear_transpose_apply (S : Mat d) (x : V d) (i : State d) :
    linear S.transpose x i = ∑ j, x j * S j i := by
  simp [linear_apply,mul_comm]

theorem e_apply (i j : State d) : e i j = if i = j then 1 else 0 := by
  simp [e, PiLp.single_apply, eq_comm]

@[simp] theorem norm_e (i : State d) : ‖e i‖ = 1 := by
  simp [e, EuclideanSpace.single]

theorem dot_inner (x y : V d) : dot x y = ⟪x,y⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

theorem dot_comm (x y : V d) : dot x y = dot y x := by simp [dot,mul_comm]

theorem dot_continuous (x : V d) : Continuous (dot x) := by
  simp_rw [show dot x = fun y => ⟪x,y⟫ from funext (dot_inner x)]
  exact continuous_const.inner continuous_id

@[simp] theorem dot_e (x : V d) (i : State d) : dot x (e i) = x i := by
  simp [dot,e_apply,mul_ite]

@[simp] theorem e_dot (i : State d) (x : V d) : dot (e i) x = x i := by rw [dot_comm,dot_e]

theorem dot_add (x y z : V d) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot_inner,inner_add_right]

theorem dot_sub (x y z : V d) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot_inner,inner_sub_right]

theorem dot_smul (x y : V d) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot_inner, real_inner_smul_right]

theorem dot_sum {ι : Type*} (x : V d) (s : Finset ι) (f : ι → V d) :
    dot x (∑ i ∈ s, f i) = ∑ i ∈ s, dot x (f i) := by
  simp only [dot_inner, inner_sum]

@[simp] theorem Arm.row_apply (D : Arm d) (i : State d) (a : Bool) (j : State d) :
    D.row i a j = D.P a i j := rfl
@[simp] theorem Arm.transition_apply (D : Arm d) (f : Rule d) (i j : State d) :
    D.transition f i j = D.P (f i) i j := rfl

theorem mem_tangent (x : V d) : x ∈ tangent d ↔ mass x = 0 := by
  simp [tangent, mass, LinearMap.sum_apply]

end Whittle
