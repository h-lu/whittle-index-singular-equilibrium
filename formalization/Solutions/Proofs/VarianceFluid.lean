/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceIndex
public import Solutions.Proofs.PriorityPieces
public import Solutions.Proofs.CovarianceAlgebra

/-! # Type mixing, the high-count excess after two steps and passive evolution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins Finset
namespace Variance

theorem passive_cube : (arm.P false)^3 = Matrix.of (fun _ j => cut.p j) := by
  ext i j
  rw [pow_succ,sq]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_four,entry,passive,cut]

variable {m : V 4}

theorem fluid_in (hm : simplex m) : simplex (arm.fluid cut.q m) :=
  Arm.fluid_simplex stochastic _ hm

theorem split_fluid (hm : simplex m) :
    arm.fluid cut.q m 3 = tau * (1 - arm.fluid cut.q m 0) := by
  rw [Arm.fluid_apply,Arm.fluid_apply,← priority_total hm cut.q]
  simp_rw [split_row,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring

theorem eta_fluid (hm : simplex m) : dot (arm.fluid cut.q m) eta = cut.q := by
  have hs := (fluid_in hm).2
  have ht := split_fluid hm
  generalize arm.fluid cut.q m = y at hs ht ⊢
  norm_num [mass,dot,Fin.sum_univ_four,tau,eta,cut,pB,pC] at hs ht ⊢
  linarith

theorem high_fluid (m : V 4) : arm.fluid cut.q m 0 = dot m eta +
    d1 * (Arm.allocation cut.q m 1 + Arm.allocation cut.q m 3) := by
  rw [Arm.fluid_apply]
  norm_num [Fin.sum_univ_four,Fintype.sum_bool,p_high,dot]
  ring

theorem high_twice (hm : simplex m) : cut.q ≤ arm.fluid cut.q (arm.fluid cut.q m) 0 := by
  rw [high_fluid,eta_fluid hm]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num [d1])
    (add_nonneg (Arm.allocation_nonneg (fluid_in hm) _ _) (Arm.allocation_nonneg (fluid_in hm) _ _)))

theorem passive_step (hm : simplex m) (hh : cut.q ≤ m 0) :
    arm.fluid cut.q m = linear (arm.P false).transpose m := by
  have hs : Straddles cut.q m 0 := by
    rw [Straddles,through_eq,before_first _ rfl,zero_add]
    exact ⟨by norm_num [cut],hh⟩
  have he : arm.transition (Arm.below 0) = arm.P false := by
    ext i j
    simp [Arm.transition,Arm.below]
  have hz : arm.activeShift 0 = 0 := by
    rw [Arm.activeShift,sub_eq_zero]
    ext j
    fin_cases j <;> norm_num [Arm.row_apply,entry,active,passive]
  rw [arm.fluid_piece hm hs,hz,smul_zero,add_zero,he]

theorem passive_three (hm : simplex m) :
    linear (arm.P false).transpose
      (linear (arm.P false).transpose (linear (arm.P false).transpose m)) = cut.p := by
  rw [← linear_mul,← linear_mul,← sq,← pow_succ,← Matrix.transpose_pow,passive_cube]
  ext i
  rw [linear_transpose_apply]
  simp only [Matrix.of_apply,← sum_mul]
  rw [show ∑ i, m i = 1 from hm.2,one_mul]

end Variance
end Whittle
