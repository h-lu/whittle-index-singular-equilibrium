/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExchangeTensor

/-! # The measurable linear minimizer and the exact priority gap at each state -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {ν β : ℝ} {x u : V 4}

theorem alternative_proj (hx : x ∈ tangent 4) (β : ℝ) :
    raiseC β (cut.proj arm x) = raiseC β x := by
  rw [raiseC,raiseC,high_proj hx]

theorem alternative_cont (β : ℝ) : Continuous (raiseC β) := by
  apply vec_continuous.comp
  apply continuous_pi
  intro j
  have ht := coord_continuous (d:=4) 0
  fin_cases j <;> simp only [Fin.zero_eta,Fin.isValue,Fin.reduceFinMk,Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> fun_prop

theorem face_direction (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tangent 4)
    (hu : u ∈ cut.face arm ν β .optimum (cut.proj arm x)) :
    u - raiseC β x = u 1 • (e 1-e 3) := by
  obtain ⟨ha,h₀,h₂⟩ := (high_minimizers hν β (cut.proj_tangent arm x) u).mp hu
  have he := ((quota _ _ _).mp ha).2
  rw [high_proj hx] at h₀ he
  have hh : u 3 - max (β-x 0) 0 = -u 1 := by
    linarith only [he,h₀,h₂,shortage_identity β (x 0)]
  ext i
  fin_cases i <;> norm_num [raiseC,e_apply,h₀,h₂,excess,hh]

theorem delta_value (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tangent 4)
    (hu : u ∈ cut.face arm ν β .optimum (cut.proj arm x)) :
    cut.d0 arm ν β .optimum (cut.proj arm x) u -
      cut.d0 arm ν β .optimum (cut.proj arm x) (raiseC β x) =
    u 1 * (d1 * (pC-pB) * deriv (deriv (smoothHigh β)) (dot eta x + move β (x 0))) := by
  obtain ⟨L,hL⟩ := (data hν).d0_rows.linear β _ (cut.proj_mem arm x)
  rw [← exchange_cost hν β hx,hL,← map_sub,face_direction hν hx hu,map_smul,smul_eq_mul]

theorem select_C (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    cut.LinearSelects arm ν β (raiseC β) := by
  refine ⟨⟨(alternative_cont β).measurable,fun _ hx => high_alternative hν β hx⟩,?_⟩
  intro x hx
  refine ⟨alternative_proj hx β,⟨_,high_alternative hν β (cut.proj_tangent arm x),?_⟩,?_⟩
  · rw [alternative_proj hx]
  rintro _ ⟨u,hu,rfl⟩
  apply sub_nonneg.mp
  rw [delta_value hν hx hu]
  have ha : u ∈ cut.actions β (cut.proj arm x) := hu.1
  exact mul_nonneg (ha.1 _) (mul_pos factor_pos (high_strict _ _)).le

theorem priority_gap (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tangent 4) (β : ℝ) :
    cut.linearGap arm ν β .optimum x (cut.w β x) =
      max (β-x 0) 0 * (d1 * (pC-pB) * deriv (deriv (smoothHigh β)) (dot eta x + move β (x 0))) := by
  have he := ((data hν).linearGap_zero β x (raiseC β x)).mpr ((select_C hν β).2 x hx).2
  have hw : cut.w β x ∈ cut.face arm ν β .optimum (cut.proj arm x) := by
    rw [cut.w_proj arm hx]
    exact high_priority hν β (cut.proj_tangent arm x)
  unfold Cut.linearGap at he ⊢
  rw [← sub_eq_zero.mp he,delta_value hν hx hw]
  norm_num [w_high,e_apply]

end Variance
end Whittle
