/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LinearFibers
public import Solutions.Proofs.ParameterMean

/-! # Equation systems for the entire set of optimal actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support EqualitySystem
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K : ℝ} {x u : V d}

def optimalMatrix (C : Cut d) (D : Arm d) (ν : ℝ) : V d →ₗ[ℝ] ℝ × V d × ℝ where
  toFun w := (dot C.s w, C.proj D (C.B D w), dot (C.cost D ν) w)
  map_add' := by intros; simp only [dot_add,map_add,Prod.mk_add_mk]
  map_smul' := by intros; simp only [dot_smul,map_smul,RingHom.id_apply,Prod.smul_mk,smul_eq_mul]

def optimalRhs (C : Cut d) (D : Arm d) (ν β : ℝ) (x : V d) : ℝ × V d × ℝ :=
  (β-dot C.H x, C.projectedMean D ν β .optimum (C.proj D x) - C.proj D (C.A D x),
    firstCost C D ν β (C.proj D x))

namespace Candidate
variable (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) (hr : C.Rank D)
include H h hS hs hr

theorem minimum_iff (hx : x ∈ tangent d) :
    u ∈ C.minimizers D ν β (C.proj D x) ↔
      u ∈ C.actions β x ∧ C.proj D (C.B D u) =
        C.projectedMean D ν β .optimum (C.proj D x) - C.proj D (C.A D x) ∧
        dot (C.cost D ν) u = firstCost C D ν β (C.proj D x) := by
  constructor
  · intro hu
    obtain ⟨he,hm⟩ := H.common_projected h hS hs hr hx hu
    rw [drift,map_add] at hm
    exact ⟨C.actions_proj D hx β ▸ hu.1,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hm),he⟩
  rintro ⟨ha,hb,hc⟩
  obtain ⟨w,hw⟩ := H.minima hx
  obtain ⟨hc',hm⟩ := H.common_projected h hS hs hr hx
    (show w ∈ C.minimizers D ν β (C.proj D x) by rwa [← H.minima_projection h hS.1 hx])
  have he : C.proj D (C.drift D x u) = C.proj D (C.drift D x w) := by
    rw [hm,drift,map_add,hb,add_sub_cancel]
  have hf := H.normal.factor.smooth h hS.1 (C.drift_mem hS.1 hx u) (C.drift_mem hS.1 hx w) he
  rw [← H.minima_projection h hS.1 hx]
  refine ⟨ha,?_⟩
  rw [residual,objective,hc,← hc',hf]
  exact hw.2

theorem fiber_eq (hx : x ∈ tangent d) :
    C.minimizers D ν β (C.proj D x) = fiber (C.optimalMatrix D ν) (C.optimalRhs D ν β x) := by
  ext u
  rw [H.minimum_iff h hS hs hr hx]
  simp only [fiber,optimalMatrix,optimalRhs,actions,Set.mem_ofPred_eq,
    LinearMap.coe_mk, AddHom.coe_mk,Prod.mk.injEq,and_assoc]

theorem compact_fiber (hx : x ∈ tangent d) :
    IsCompact (C.minimizers D ν β (C.proj D x)) ∧ Convex ℝ (C.minimizers D ν β (C.proj D x)) := by
  have hc := structure_fiber (C.optimalMatrix D ν) (C.optimalRhs D ν β x)
  rw [← H.fiber_eq h hS hs hr hx] at hc
  obtain ⟨M,_,hm⟩ := h.minimum_bound hS hs (show 0 < |β|+1 by positivity)
  refine ⟨(isCompact_closedBall 0 (M*(1+‖C.proj D x‖))).of_isClosed_subset hc.1 ?_,hc.2⟩
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hm _ (by linarith) _ (C.proj_tangent D _) _ hu

end Candidate
end Cut
end Whittle
