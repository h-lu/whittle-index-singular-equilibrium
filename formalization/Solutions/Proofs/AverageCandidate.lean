/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CompactValues

/-! # Subsequential average-cost equations with an unidentified scalar -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {K ν β J R : ℝ} {t : ℕ → ℝ}
    {g : V d → ℝ}

def tangentExt (g : V d → ℝ) (x : V d) := g ((tangent d).starProjection x)

theorem tangentExt_eq {x : V d} (hx : x ∈ tangent d) :
    tangentExt g x = g x := by rw [tangentExt,Submodule.starProjection_eq_self_iff.mpr hx]

theorem tangentExt_v (C : Cut d) (D : Arm d) (ν β : ℝ) :
    tangentExt (C.v D ν β) = C.v D ν β := by
  funext x
  rw [tangentExt,Cut.v,Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  rfl

theorem ValueLip.extend (hk : 0 ≤ K)
    (he : ∀ x ∈ tangent d, ∀ y ∈ tangent d, |g x-g y| ≤ K*‖x-y‖) :
    ValueLip (tangentExt g) K := by
  refine ⟨hk,fun x y => ?_⟩
  have ha := he _ ((tangent d).starProjection_apply_mem x)
    _ ((tangent d).starProjection_apply_mem y)
  rw [← map_sub] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) hk)

namespace Cut
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)

structure Candidate (C : Cut d) (D : Arm d) (ν β K J : ℝ) (g : V d → ℝ) : Prop where
  normal : C.Normalized D ν β 1 K J g
  lower : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ x ∈ tangent d, -M-ε*‖x‖ ≤ g x

namespace TrackingData
include T h hS hs

theorem inherited {ε : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R → ∀ g, C.DiscountLimit D ν β g →
      ∀ x ∈ tangent d, -M-ε*‖x‖ ≤ g x := by
  obtain ⟨M,hM,hb⟩ := T.lower h hS hs hR hε
  refine ⟨M,hM,?_⟩
  intro β hβ f hf x hx
  obtain ⟨s,ht,_,he⟩ := T.bias_limit h hS hs hf
  exact ge_of_tendsto' (he _ hx) (fun n => hb _ hβ _ (ht n) _ hx)

theorem cluster (ht : ∀ n, t n ∈ Set.Ioo (0:ℝ) 1) (he : Tendsto t atTop (𝓝 1))
    (hv : ∀ x ∈ tangent d, Tendsto (fun n => C.discountBias D ν β (t n) x) atTop (𝓝 (g x)))
    (hj : Tendsto (fun n => discountedRho C D ν β (t n)) atTop (𝓝 J)) :
    C.Candidate D ν β T.K J (tangentExt g) := by
  let F := fun n => C.discountBias D ν β (t n)
  have H (n : ℕ) := T.normalized h hS hs (ht n) β
  have hl (x) (hx : x ∈ tangent d) :
      Tendsto (fun n => F n x) atTop (𝓝 (tangentExt g x)) := by
    rw [tangentExt_eq hx]
    exact hv x hx
  have hR : 0 < |β|+1 := by positivity
  have hb : |β| ≤ |β|+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hl _ (tangent d).zero_mem)
      tendsto_const_nhds (Eventually.of_forall fun n => (H n).zero)
  · apply ValueLip.extend T.k_nonneg
    intro x hx y hy
    exact le_of_tendsto' ((hv _ hx).sub (hv _ hy)).abs (fun n => (H n).lip.bound _ _)
  · intro x hx
    exact tendsto_nhds_unique_of_eventuallyEq (hl _ hx) (hl _ (C.proj_tangent D x))
      (Eventually.of_forall fun n => (H n).factor x hx)
  · refine ⟨(tangent d).convex,?_⟩
    intro x hx y hy a b ha hb' hab
    exact le_of_tendsto_of_tendsto' (hl _ ((tangent d).convex hx hy ha hb' hab))
      (((hl _ hx).const_mul a).add ((hl _ hy).const_mul b))
      (fun n => (H n).convex.2 hx hy ha hb' hab)
  · apply Equation.limit (F := fun n x => discountedRho C D ν β (t n) + F n x)
      h hS.1 (fun n => (H n).lip) hl he (fun x hx => hj.add (hl _ hx)) (fun n => (H n).equation)
    intro x hx
    obtain ⟨M,_,hm⟩ := T.actions h hS hs hR
    exact ⟨M*(1+‖x‖),fun n u hu hu' => (norm_le_l1 u).trans (hm _ hb _ (ht n) _ hx u hu hu')⟩
  · intro ε hε
    obtain ⟨M,hM,hm⟩ := T.lower h hS hs hR hε
    exact ⟨M,hM,fun _ hx => ge_of_tendsto' (hl _ hx) (fun n => hm _ hb _ (ht n) _ hx)⟩

theorem scalar_subseq (β : ℝ) (ht : ∀ n, t n ∈ Set.Ioo (0:ℝ) 1) :
    ∃ J : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => discountedRho C D ν β (t (φ n))) atTop (𝓝 J) := by
  obtain ⟨J,_,φ,hφ,hj⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => discountedRho C D ν β (t n)) (fun n =>
      T.rho_bound h hS hs (ht n) (β := β) le_rfl)
  exact ⟨J,φ,hφ,hj⟩

theorem v_candidate (β : ℝ) :
    ∃ J, C.Candidate D ν β T.K J (C.v D ν β) := by
  obtain ⟨t,ht,he,hv⟩ := T.bias_limit h hS hs (T.v_limit h hS hs β)
  obtain ⟨J,φ,hφ,hj⟩ := T.scalar_subseq h hS hs β ht
  have hc := T.cluster h hS hs (t := t ∘ φ) (fun _ => ht _) (he.comp hφ.tendsto_atTop)
    (g := C.v D ν β) (fun _ hx => (hv _ hx).comp hφ.tendsto_atTop) hj
  rw [tangentExt_v] at hc
  exact ⟨J,hc⟩

end TrackingData
end Cut
end Whittle
