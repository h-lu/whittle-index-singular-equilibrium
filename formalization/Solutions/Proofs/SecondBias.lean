/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondSeries

/-! # The visible Poisson potential and the full second bias -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch} {x y : V d}

def Cut.visibleBias (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (y : V d) :=
  ∑' n, secondSeries C D ν β i y n

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem visible_profile : C.Profile D (growth i) (fun β => C.visibleBias D ν β i) :=
  H.second_series.profile

theorem visible_equation (β : ℝ) (hy : y ∈ C.visible D) :
    C.visibleBias D ν β i y - C.Ykernel D ν β i (C.visibleBias D ν β i) y =
      C.secondCost D ν β i y - S C D ν β i := by
  unfold Cut.visibleBias
  rw [H.second_series.kernel,(H.second_summable β hy).tsum_eq_zero_add]
  suffices he : (∑' n, C.Ykernel D ν β i (fun z => secondSeries C D ν β i z n) y) =
      ∑' n, secondSeries C D ν β i y (n+1) by
    rw [he,add_sub_cancel_right]
    rfl
  apply tsum_congr
  intro n
  have hi := (H.second_profile.iterate H n).next_int ν β i y
  simp only [secondSeries,Cut.Ykernel,Function.iterate_succ_apply']
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]

theorem second_cont :
    Continuous (fun p : ℝ × V d => secondBias C D ν p.1 i p.2) :=
  H.rowBias_cont.add H.visible_profile.cont

theorem second_growth (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x, |secondBias C D ν β i x| ≤ A*(1+‖x‖)^(growth i) := by
  obtain ⟨A,hA,ha⟩ := H.rowBias_bound hR
  obtain ⟨B,hB,hb⟩ := H.visible_profile.window hR
  refine ⟨A+B,by positivity,fun β hβ x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha β hβ x) ((hb β hβ).bound x))

theorem row_shift (β : ℝ) (m : V d) :
    Integrable (fun z => C.rowBias D ν β i (m+z)) (C.noise D) :=
  H.B0_rows.integral β m m 1

theorem second_shift (β : ℝ) (m : V d) :
    Integrable (fun z => secondBias C D ν β i (m+z)) (C.noise D) :=
  (H.row_shift β m).add (H.visible_profile.shift β m).integrable

theorem second_smooth_eq (β : ℝ) (m : V d) :
    C.smooth D (secondBias C D ν β i) m =
      C.smooth D (C.rowBias D ν β i) m +
      C.projectedSmooth D (C.visibleBias D ν β i) m := by
  rw [Cut.projected_formula]
  exact integral_add (H.row_shift β m) (H.visible_profile.shift β m).integrable

theorem second_identity {u : V d} (hx : x ∈ tangent d)
    (hu : u ∈ C.face D ν β i (C.proj D x)) :
    secondObjective C D ν β i x u =
      secondBias C D ν β i x + S C D ν β i + C.linearGap D ν β i x u := by
  have ht : C.projectedSmooth D (C.visibleBias D ν β i) (C.drift D x u) =
      C.Ykernel D ν β i (C.visibleBias D ν β i) (C.proj D x) := by
    rw [Cut.Ykernel_smooth,H.mean_face hx hu,Cut.projectedSmooth,Cut.projectedSmooth,Cut.proj_proj]
  rw [secondObjective,H.second_smooth_eq,← add_assoc,H.row_balance hx hu,ht]
  change _ = C.rowBias D ν β i x + C.visibleBias D ν β i (C.proj D x) + _ + _
  linarith only [H.visible_equation β (C.proj_mem D x)]

theorem second_least (β : ℝ) (hx : x ∈ tangent d) :
    IsLeast (secondObjective C D ν β i x '' C.face D ν β i (C.proj D x))
      (secondBias C D ν β i x + S C D ν β i) := by
  constructor
  · have hl := H.least β (C.proj_mem D x)
    obtain ⟨u,hu,he⟩ := hl.1
    exact ⟨u,hu,by rw [H.second_identity hx hu,Cut.linearGap,he,sub_self,add_zero]⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [H.second_identity hx hu]
  exact le_add_of_nonneg_right (H.linearGap_nonneg hu)

end Support.BranchData
end Whittle
