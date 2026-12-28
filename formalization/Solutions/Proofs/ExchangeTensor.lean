/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExchangeRows

/-! # Exact contraction of the categorical covariance difference after projection -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {ν : ℝ} {x : V 4}

theorem same_projection : cut.proj arm (e 2) = cut.proj arm (e 1) := by
  have ht : e 2 - e 1 ∈ tangent 4 := by
    rw [mem_tangent]
    norm_num [mass,Fin.sum_univ_four,e_apply]
  have hi := (invisible ht).mpr (by norm_num [coord,e_apply,dot_sub,eta])
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (Cut.proj_zero hi))

theorem axis_formula : axis = cut.proj arm (e 0) - (4/5 : ℝ) • cut.proj arm (e 1) -
    (1/5 : ℝ) • cut.proj arm (e 3) := by
  have he : sectionPoint 1 0 = e 0 - (4/5 : ℝ) • e 1 - (1/5 : ℝ) • e 3 := by
    ext j
    fin_cases j <;> norm_num [sectionPoint,e_apply]
  rw [axis,he,map_sub,map_sub,map_smul,map_smul]

theorem exchanged_matrix :
    (∑ k, (e 1-e 3 : V 4) k • cut.deltaCov arm k) =
      cut.deltaCov arm 1 - cut.deltaCov arm 3 := by
  norm_num [Fin.sum_univ_four,e_apply,sub_eq_add_neg]

set_option maxHeartbeats 1600000 in
/-- The identity holds for an arbitrary bilinear form on the projected coordinates.
No assumption of diagonal or symmetric second derivatives is required. -/
theorem projected_contraction (T : V 4 →L[ℝ] V 4 →L[ℝ] ℝ) :
    (∑ i, ∑ j, (cut.deltaCov arm 1 - cut.deltaCov arm 3) i j *
      T (cut.proj arm (e i)) (cut.proj arm (e j))) / natReal 2 =
        d1*(pC-pB)*T axis axis := by
  rw [axis_formula]
  simp only [Fin.sum_univ_four,map_sub,map_smul,sub_apply,
    smul_apply,smul_eq_mul,same_projection]
  norm_num [Cut.deltaCov,Cut.baseCov,catCov,Cut.high,cut,Arm.row_apply,entry,active,
    passive,natReal,d1,pC,pB]
  ring

theorem hessian_visible (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ cut.visible arm)
    (v w : V 4) :
    iteratedFDeriv ℝ 2 (projected ν β) x ![v,w] =
      fderiv ℝ (fderiv ℝ (projected ν β)) x (cut.proj arm v) (cut.proj arm w) := by
  have he : projected ν β ∘ cut.proj arm = projected ν β := by
    ext y
    simp only [Function.comp_apply,projected,Cut.projectedSmooth,Cut.proj_proj]
  have hh := (cut.proj arm).iteratedFDeriv_comp_right (projected_diff hν β) x
    (i := 2) (by simp)
  rw [he,Cut.proj_self hx] at hh
  rw [hh,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
  rfl

theorem exchange_contraction (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β m : ℝ) :
    contract2 (cut.deltaCov arm 1 - cut.deltaCov arm 3) (projected ν β)
      (m • axis) / natReal 2 =
        d1*(pC-pB)*deriv (deriv (smoothHigh β)) m := by
  unfold contract2
  have hm := (cut.visible arm).smul_mem m axis_visible
  simp_rw [hessian_visible hν β hm]
  rw [projected_contraction,← axis_second hν,diagonal,iteratedFDeriv_two_apply]

theorem exchange_cost (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4) :
    cut.d0 arm ν β .optimum (cut.proj arm x) (e 1 - e 3) =
      d1 * (pC - pB) * deriv (deriv (smoothHigh β)) (dot eta x + move β (x 0)) := by
  rw [exchange_row hν,Cut.actionRow,exchanged_matrix,optimal_axis hν β hx]
  exact exchange_contraction hν _ _

end Variance
end Whittle
