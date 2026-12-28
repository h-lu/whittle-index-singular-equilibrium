/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ConditionalNoise
public import Whittle.Support.Stationary

/-! # Visible and invisible directions of the future quotas -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y : V d}

theorem mem_invisible (C : Cut d) (D : Arm d) (x : V d) :
    x ∈ C.invisible D ↔ x ∈ tangent d ∧ ∀ n : ℕ, dot C.H ((C.A D ^ n) x) = 0 := by
  simp [invisible,Submodule.mem_iInf,dot_inner]

theorem invisible_mem (hx : x ∈ C.invisible D) : x ∈ tangent d := hx.1

theorem invisible_H (hx : x ∈ C.invisible D) : dot C.H x = 0 := by
  simpa using ((C.mem_invisible D x).mp hx).2 0

theorem invisible_A (hD : D.Stochastic) (hx : x ∈ C.invisible D) :
    C.A D x ∈ C.invisible D := by
  rw [mem_invisible] at *
  refine ⟨C.A_mem hD hx.1,fun n => ?_⟩
  simpa only [pow_succ,mul_apply_eq_comp] using hx.2 (n+1)

theorem visible_mem (hx : x ∈ C.visible D) : x ∈ tangent d := hx.1

theorem invisible_perp (hx : x ∈ C.invisible D) : x ∈ (C.visible D)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  exact (Submodule.mem_orthogonal _ _).mp hy.2 x hx

theorem proj_mem (C : Cut d) (D : Arm d) (x : V d) :
    C.proj D x ∈ C.visible D := Submodule.starProjection_apply_mem _ _

theorem proj_tangent (C : Cut d) (D : Arm d) (x : V d) :
    C.proj D x ∈ tangent d := (C.proj_mem D x).1

theorem proj_zero (hx : x ∈ C.invisible D) : C.proj D x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr (invisible_perp hx)

theorem proj_self (hx : x ∈ C.visible D) : C.proj D x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

@[simp] theorem proj_proj (C : Cut d) (D : Arm d) (x : V d) :
    C.proj D (C.proj D x) = C.proj D x := proj_self (C.proj_mem D x)

theorem norm_proj (C : Cut d) (D : Arm d) (x : V d) : ‖C.proj D x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le _ _

theorem proj_dot (C : Cut d) (D : Arm d) (x y : V d) :
    dot (C.proj D x) y = dot x (C.proj D y) := by
  rw [dot_inner,dot_inner,proj,Submodule.inner_starProjection_left_eq_right]

theorem sub_proj (C : Cut d) (D : Arm d) (hx : x ∈ tangent d) :
    x - C.proj D x ∈ C.invisible D := by
  let z := (C.invisible D).starProjection x
  have hz : z ∈ C.invisible D := Submodule.starProjection_apply_mem _ _
  have hv : x-z ∈ C.visible D :=
    ⟨(tangent d).sub_mem hx hz.1,Submodule.sub_starProjection_mem_orthogonal _⟩
  have hp : C.proj D x = x-z := by
    apply Submodule.eq_starProjection_of_mem_orthogonal hv
    rw [sub_sub_cancel]
    exact invisible_perp hz
  rwa [hp,sub_sub_cancel]

theorem H_proj (C : Cut d) (D : Arm d) (hx : x ∈ tangent d) :
    dot C.H x = dot C.H (C.proj D x) :=
  sub_eq_zero.mp ((dot_sub _ _ _).symm.trans (invisible_H (C.sub_proj D hx)))

theorem actions_proj (C : Cut d) (D : Arm d) (hx : x ∈ tangent d) (β : ℝ) :
    C.actions β x = C.actions β (C.proj D x) := by simp only [actions,C.H_proj D hx]

theorem w_proj (C : Cut d) (D : Arm d) (hx : x ∈ tangent d) (β : ℝ) :
    C.w β x = C.w β (C.proj D x) := by rw [w,C.H_proj D hx]; rfl

theorem proj_A (C : Cut d) (hD : D.Stochastic) (hx : x ∈ tangent d) :
    C.proj D (C.A D x) = C.proj D (C.A D (C.proj D x)) := by
  have h := proj_zero (invisible_A hD (C.sub_proj D hx))
  rw [map_sub,map_sub] at h
  exact sub_eq_zero.mp h

theorem proj_drift (C : Cut d) (hD : D.Stochastic) (hx : x ∈ tangent d) (u) :
    C.proj D (C.drift D x u) = C.proj D (C.drift D (C.proj D x) u) := by
  rw [drift,drift,map_add,map_add,C.proj_A hD hx]

theorem proj_f (C : Cut d) (hD : D.Stochastic) (hx : x ∈ tangent d) (β : ℝ) :
    C.proj D (C.f D β x) = C.proj D (C.f D β (C.proj D x)) := by
  rw [f,f,C.w_proj D hx,C.proj_drift hD hx]

end Cut
end Whittle
