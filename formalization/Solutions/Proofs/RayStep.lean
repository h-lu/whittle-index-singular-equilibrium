/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GainResidual

/-! # Uniform Bellman comparison on a scaled deterministic step -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K a : ℝ} {x u : V d}

theorem w_scaled (C : Cut d) (ha : 0 ≤ a) (x : V d) :
    C.w 0 (a • x) = a • C.w 0 x := by
  simp only [w,dot_smul,sub_zero,zero_sub,smul_add,smul_smul,
    mul_max_of_nonneg _ _ ha,mul_zero,mul_neg]

theorem ray_allowed (h : C.Singular D) (β : ℝ) (ha : 0 ≤ a) (hu : u ∈ C.actions 0 x) :
    a • u + C.w β 0 ∈ C.actions β (a • x) := by
  have hw := h.w_mem β 0
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (hw.1 i),?_⟩
  rw [dot_add,dot_smul,hu.2,hw.2,dot_smul,dot_inner C.H 0,inner_zero_right]
  ring

theorem w_scale_error (C : Cut d) (β : ℝ) (ha : 0 ≤ a) (x : V d) :
    ‖C.w β (a • x) - a • C.w 0 x‖ ≤ 2 * |β| := by
  rw [← w_scaled C ha]
  simpa only [sub_self,norm_zero,mul_zero,zero_add,sub_zero] using
    C.w_bound β 0 (a • x) (a • x)

namespace Candidate
variable (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
include H

theorem ray_error : ∃ M : ℝ, ∀ (a : ℝ) (x u w : V d), ‖w - a • u‖ ≤ 2*|β| →
    |C.v D ν β (a • x) - a * dot (C.cost D ν) u - C.v D ν β (a • C.drift D x u) +
      C.residual D ν β (a • x) w| ≤ M := by
  obtain ⟨L,hL,hl⟩ := linear_bound (C.B D)
  refine ⟨‖C.cost D ν‖ * (2*|β|) + K * (L * (2*|β|)) + K*C.firstNoise D +
    |C.JOpt D ν β|,?_⟩
  intro a x u w hw
  have hc := (abs_dot (C.cost D ν) (w - a • u)).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [dot_sub,dot_smul] at hc
  have hd : ‖C.drift D (a • x) w - a • C.drift D x u‖ ≤ L * (2*|β|) := by
    rw [drift,drift,map_smul,smul_add,add_sub_add_left_eq_sub,← map_smul,← map_sub]
    exact (hl _).trans (mul_le_mul_of_nonneg_left hw hL)
  have hv := (H.normal.lip.bound (C.drift D (a • x) w) (a • C.drift D x u)).trans
    (mul_le_mul_of_nonneg_left hd H.normal.lip.pos)
  have hs := H.normal.lip.smooth_error C D (C.drift D (a • x) w)
  unfold residual objective firstNoise
  rw [abs_le] at hc hv hs ⊢
  constructor <;> linarith only [hc,hv,hs,le_abs_self (C.JOpt D ν β),neg_le_abs (C.JOpt D ν β)]

theorem ray_steps (h : C.Singular D)
    (he : ∀ x ∈ tangent d, C.w β x ∈ C.minimizers D ν β x) :
    ∃ M : ℝ, ∀ a : ℝ, 0 ≤ a → ∀ x ∈ tangent d,
      |C.v D ν β (a • x) - a * C.wCost D ν 0 x - C.v D ν β (a • C.f D 0 x)| ≤ M ∧
      ∀ u ∈ C.actions 0 x, C.v D ν β (a • x) ≤
        a * dot (C.cost D ν) u + C.v D ν β (a • C.drift D x u) + M := by
  obtain ⟨M,hm⟩ := H.ray_error
  refine ⟨M,?_⟩
  intro a ha x hx
  have ht := (tangent d).smul_mem a hx
  constructor
  · have hc := hm _ x _ _ (C.w_scale_error β ha x)
    rw [(he _ ht).2,add_zero] at hc
    exact hc
  intro u hu
  have hb : ‖a • u + C.w β 0 - a • u‖ ≤ 2*|β| := by
    rw [add_sub_cancel_left]
    simpa using C.w_scale_error β ha 0
  have hl := (abs_le.mp (hm a x u _ hb)).2
  linarith only [hl,H.residual_nonneg ht (ray_allowed h β ha hu)]

end Candidate
end Cut
end Whittle
