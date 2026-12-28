/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PowerDecay
public import Whittle.Support.Orders

/-! # Contraction on zero-mass vectors from the diameter of the row images -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {x : V d}

theorem l1_smul (a : ℝ) (x : V d) : l1 (a • x) = |a| * l1 x := by
  simp only [l1,PiLp.smul_apply,smul_eq_mul,abs_mul,mul_sum]

theorem l1_triangle (x y : V d) : l1 (x+y) ≤ l1 x + l1 y := by
  simp only [l1,PiLp.add_apply,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

theorem l1_sum {I : Type*} (s : Finset I) (x : I → V d) :
    l1 (∑ i ∈ s, x i) ≤ ∑ i ∈ s, l1 (x i) := by
  simp only [l1,vsum_apply]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem l1_sub_swap (x y : V d) : l1 (x-y) = l1 (y-x) := by
  unfold l1
  exact sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem continuous_l1 (d : ℕ) : Continuous (l1 (d := d)) :=
  continuous_finsetSum _ fun i _ => (coord_continuous i).abs

theorem l1_tangent_coord (hx : x ∈ tangent d) (i : State d) : 2*|x i| ≤ l1 x := by
  classical
  have he : ∑ j ∈ univ.erase i, x j = -x i := by
    rw [eq_neg_iff_add_eq_zero,sum_erase_add _ _ (mem_univ i)]
    exact (mem_tangent _).mp hx
  rw [l1,← add_sum_erase _ _ (mem_univ i),two_mul]
  have h := abs_sum_le_sum_abs (fun j => x j) (univ.erase i)
  rw [he,abs_neg] at h
  exact add_le_add_right h _

theorem l1_diameter {L : ℝ} (T : V d →ₗ[ℝ] V d)
    (hb : ∀ i j, l1 (T (e i) - T (e j)) ≤ 2*L) (hx : x ∈ tangent d) :
    l1 (T x) ≤ L * l1 x := by
  by_cases hz : x = 0
  · simp [hz,l1]
  have hp : 0 < l1 x := (norm_pos_iff.mpr hz).trans_le (norm_le_l1 _)
  let p := fun i => |x i|+x i
  let q := fun i => |x i|-x i
  have h : ∑ i, x i = 0 := (mem_tangent _).mp hx
  have h₁ : ∑ i, p i = l1 x := by simp [p,sum_add_distrib,h,l1]
  have h₂ : ∑ i, q i = l1 x := by simp [q,sum_sub_distrib,h,l1]
  have he : ∑ i, ∑ j, (p i*q j) • (T (e i) - T (e j)) = (2*l1 x) • T x := by
    simp only [smul_sub,sum_sub_distrib]
    rw [sum_comm (f := fun i j => (p i*q j) • T (e j))]
    simp only [← Finset.sum_smul,← mul_sum,← sum_mul,h₁,h₂]
    rw [← sum_sub_distrib]
    have ha (i) : p i*l1 x - l1 x*q i = (2*l1 x) * x i := by dsimp [p,q]; ring
    simp only [← sub_smul,ha]
    simp only [mul_smul (2*l1 x),← smul_sum]
    congr 1
    simp only [← map_smul,← map_sum,expansion_e]
  apply le_of_mul_le_mul_left _ (show 0 < 2*l1 x by positivity)
  rw [← abs_of_pos (show 0 < 2*l1 x by positivity),← l1_smul,← he,
    abs_of_pos (show 0 < 2*l1 x by positivity)]
  refine (l1_sum _ _).trans ((sum_le_sum fun i _ => (l1_sum _ _).trans
    (sum_le_sum fun j _ => show _ ≤ p i*q j * (2*L) from ?_)).trans_eq ?_)
  · have hn : 0 ≤ p i*q j := mul_nonneg (by dsimp [p]; linarith [neg_le_abs (x i)])
      (sub_nonneg.mpr (le_abs_self _))
    rw [l1_smul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hb _ _) hn
  · simp only [← sum_mul,← mul_sum,h₁,h₂]
    ring

end Whittle
