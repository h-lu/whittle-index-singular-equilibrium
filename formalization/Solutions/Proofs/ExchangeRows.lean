/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Scalar

/-! # The two identical threshold rows annihilate the propagated exchange -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {ν : ℝ} {x y : V 4}

theorem exchange_change :
    cut.change arm 1 - cut.change arm 3 = (21/20 : ℝ) • (e 1 - e 2) := by
  ext i
  fin_cases i <;> norm_num [Cut.change,Cut.high,cut,Arm.row_apply,entry,active,passive,e_apply]

theorem row_identical : arm.row 1 (cut.high 1) = arm.row 2 (cut.high 2) := by
  ext i
  fin_cases i <;> norm_num [Cut.high,cut,Arm.row_apply,entry,passive]

theorem exchange_killed : cut.A arm (cut.change arm 1 - cut.change arm 3) = 0 := by
  rw [exchange_change,map_smul]
  have he : cut.A arm (e 1-e 2) = 0 := by
    ext i
    norm_num [Cut.A_apply,Fin.sum_univ_four,e_apply]
    have ht : arm.P (cut.high 1) 1 i = arm.P (cut.high 2) 2 i := congrArg (· i) row_identical
    rw [ht]
    ring
  rw [he,smul_zero]

theorem exchange_cov :
    (∑ k, cut.B arm (e 1 - e 3) k • cut.baseCov arm k) = 0 := by
  have he : cut.baseCov arm 1 = cut.baseCov arm 2 := by
    rw [Cut.baseCov,Cut.baseCov,row_identical]
  rw [map_sub,Cut.B_e,Cut.B_e,exchange_change]
  norm_num [Fin.sum_univ_four,e_apply,he]

theorem exchange_B0 (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hy : y ∈ cut.visible arm) :
    cut.B0 arm ν β .optimum y (cut.B arm (e 1-e 3)) = 0 := by
  have hd := data hν
  rw [hd.B0_identity β hy (cut.B_mem stochastic _),map_sub (cut.B arm),
    Cut.B_e,Cut.B_e,exchange_killed]
  have he : cut.stateRow arm ν β .optimum y (cut.change arm 1 - cut.change arm 3) = 0 := by
    rw [← Cut.B_e,← Cut.B_e,← map_sub,Cut.stateRow,exchange_cov]
    simp [contract2]
  rw [he,zero_add,Cut.Ykernel]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  obtain ⟨L,hL⟩ := hd.B0_rows.linear β _ (cut.nextY_mem arm ν β .optimum y z)
  exact (congrFun hL 0).trans (map_zero L)

theorem exchange_row (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (y : V 4) :
    cut.d0 arm ν β .optimum y (e 1-e 3) = cut.actionRow arm ν β .optimum y (e 1-e 3) := by
  rw [Cut.d0,Cut.Ykernel]
  refine add_eq_left.mpr (integral_eq_zero_of_ae (ae_of_all _ fun z => ?_))
  exact exchange_B0 hν β (cut.nextY_mem _ _ _ _ _ z)

theorem optimal_axis (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4) :
    cut.projectedMean arm ν β .optimum (cut.proj arm x) =
      (dot eta x + move β (x 0)) • axis := by
  have hu : cut.w β x ∈ cut.face arm ν β .optimum (cut.proj arm x) := by
    rw [cut.w_proj arm hx]
    exact high_priority hν β (cut.proj_tangent arm x)
  rw [(data hν).mean_face hx hu]
  have he : dot eta (cut.drift arm x (cut.w β x)) = 0 := congrArg Prod.snd (f_coord β hx)
  rw [proj_axis (cut.drift_mem stochastic hx _) he]
  exact congrArg (· • axis) (congrArg Prod.fst (f_coord β hx))

end Variance
end Whittle
