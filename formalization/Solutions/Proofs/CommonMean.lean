/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StrictSmooth

/-! # A common projected mean and cost for all minimizing controls -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K J : ℝ}
    {x y u w : V d} {g : V d → ℝ}

theorem drift_combination (C : Cut d) (D : Arm d) (x u w : V d)
    {a b : ℝ} (hab : a+b=1) :
    C.drift D x (a • u + b • w) = a • C.drift D x u + b • C.drift D x w := by
  simp only [drift,map_add,map_smul,smul_add]
  rw [add_add_add_comm,← add_smul,hab,one_smul]

theorem Candidate.unique_mean (H : C.Candidate D ν β K J g) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hr : C.Rank D) (hx : x ∈ tangent d)
    (hu : u ∈ C.actions β x) (hue : C.bell D ν 1 g x u = J + g x)
    (hw : w ∈ C.actions β x) (hwe : C.bell D ν 1 g x w = J + g x) :
    C.proj D (C.drift D x u) = C.proj D (C.drift D x w) ∧
      dot (C.cost D ν) u = dot (C.cost D ν) w := by
  have hm : C.proj D (C.drift D x u) = C.proj D (C.drift D x w) := by
    by_contra hn
    have ha : (0:ℝ) < 1/2 := by norm_num
    have hb : (1:ℝ)/2 + 1/2 = 1 := by norm_num
    have hv := H.strict_smooth h hS hs hr (C.drift_mem hS.1 hx u)
      (C.drift_mem hS.1 hx w) hn ha ha hb
    have hl := H.normal.equation.le hx (C.actions_convex β x hu hw ha.le ha.le hb)
    rw [bell,one_mul,dot_add,dot_smul,dot_smul,drift_combination _ _ _ _ _ hb] at hl
    rw [bell,one_mul] at hue hwe
    linarith only [hv,hl,hue,hwe]
  have he := H.normal.factor.smooth h hS.1 (C.drift_mem hS.1 hx u)
    (C.drift_mem hS.1 hx w) hm
  rw [bell,he] at hue
  rw [bell] at hwe
  exact ⟨hm,add_right_cancel (hue.trans hwe.symm)⟩

namespace Candidate
variable (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) (hr : C.Rank D)
include H

theorem minima (hx : x ∈ tangent d) : (C.minimizers D ν β x).Nonempty := by
  obtain ⟨u,hu⟩ := H.normal.equation.attained hx
  exact ⟨u,mem_minimizers.mpr hu⟩

theorem minima_projection (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d) :
    C.minimizers D ν β x = C.minimizers D ν β (C.proj D x) := by
  ext u
  have he := H.normal.factor.smooth h hD (C.drift_mem hD hx u)
    (C.drift_mem hD (C.proj_tangent D x) u) (C.proj_drift hD hx u)
  rw [mem_minimizers,mem_minimizers,bell,bell,he,C.actions_proj D hx,H.normal.factor _ hx]

theorem optimum_choice (hy : y ∈ tangent d) :
    Classical.epsilon (fun u => u ∈ C.face D ν β .optimum y) ∈ C.minimizers D ν β y :=
  Classical.epsilon_spec (H.minima hy)

include h hS hs hr

theorem common (hy : y ∈ tangent d) (hu : u ∈ C.minimizers D ν β y) :
    dot (C.cost D ν) u = firstCost C D ν β y ∧
      C.proj D (C.drift D y u) = C.projectedMean D ν β .optimum y := by
  have hp := mem_minimizers.mp hu
  have hm (w) (hw : w ∈ C.minimizers D ν β y) := H.unique_mean h hS hs hr hy hp.1 hp.2
    (mem_minimizers.mp hw).1 (mem_minimizers.mp hw).2
  refine ⟨?_,(hm _ (H.optimum_choice hy)).1⟩
  have he : dot (C.cost D ν) '' C.minimizers D ν β y = {dot (C.cost D ν) u} := by
    ext r
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hm w hw).2.symm
    · rintro rfl
      exact ⟨u,hu,rfl⟩
  rw [firstCost,he,csInf_singleton]

theorem common_projected (hx : x ∈ tangent d)
    (hu : u ∈ C.minimizers D ν β (C.proj D x)) :
    dot (C.cost D ν) u = firstCost C D ν β (C.proj D x) ∧
      C.proj D (C.drift D x u) = C.projectedMean D ν β .optimum (C.proj D x) := by
  rw [C.proj_drift hS.1 hx]
  exact H.common h hS hs hr (C.proj_tangent D x) hu

end Candidate
end Cut
end Whittle
