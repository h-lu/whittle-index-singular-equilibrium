/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ControlHorizon

/-! # Pointwise limits of finite-horizon Gaussian control costs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β θ : ℝ}

def infiniteCost (C : Cut d) (D : Arm d) (ν β θ : ℝ) (x : V d) :=
  ⨆ n : ℕ, C.horizon D ν θ n β x

def firstNoise (C : Cut d) (D : Arm d) := ∫ z, ‖z‖ ∂C.noise D
theorem firstNoise_nonneg (C : Cut d) (D : Arm d) : 0 ≤ C.firstNoise D :=
  integral_nonneg norm_nonneg

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)

def topCost (R : ℝ) := T.K*C.firstNoise D + T.Q*R + 1

theorem topCost_pos {R : ℝ} (hR : 0 ≤ R) : 0 < T.topCost R :=
  add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg T.k_nonneg (C.firstNoise_nonneg D))
    (mul_nonneg T.q_nonneg hR)) one_pos

include T h hS hs hθ

theorem mono (β : ℝ) (x : V d) : Monotone (fun n => C.horizon D ν θ n β x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact (T.regular h hS hs hθ 1).nonneg β x
  | succ n ih =>
    have H := T.regular h hS hs hθ n
    have H' := T.regular h hS hs hθ (n+1)
    have H'' := T.regular h hS hs hθ (n+2)
    rw [H'.factor β x,H''.factor β x]
    have hx := C.proj_tangent D x
    obtain ⟨u,hu,he⟩ := (T.equation h hS hs hθ (n+1) β).attained hx
    rw [← he]
    refine ((T.equation h hS hs hθ n β).le hx hu).trans ?_
    unfold bell
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((H.lip β).smooth_mono (H'.lip β) h hS.1 (C.drift_mem hS.1 hx u) (fun y _ => ih y))
      hθ.1.le) _

theorem origin (n : ℕ) :
    (1-θ)*C.horizon D ν θ n 0 0 ≤ T.K*C.firstNoise D := by
  have hb := mul_nonneg T.k_nonneg (C.firstNoise_nonneg D)
  induction n with
  | zero => simpa [horizon]
  | succ n ih =>
    have H := T.regular h hS hs hθ n
    have he := (T.equation h hS hs hθ n 0).le (tangent d).zero_mem (h.w_mem _ _)
    have hv := (le_abs_self _).trans ((H.lip 0).smooth_error C D 0)
    simp only [bell,w_zero,drift,map_zero,add_zero,dot,PiLp.zero_apply,mul_zero,
      Finset.sum_const_zero,zero_add] at he
    change _ ≤ T.K * C.firstNoise D at hv
    have ht := mul_le_mul_of_nonneg_right ih hθ.1.le
    have hu := mul_le_mul_of_nonneg_left
      (show C.horizon D ν θ (n+1) 0 0 ≤ θ*(C.horizon D ν θ n 0 0 + T.K*C.firstNoise D)
        from he.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hv) hθ.1.le))
      (sub_nonneg.mpr hθ.2.le)
    nlinarith only [ht,hu,mul_nonneg (sq_nonneg (1-θ)) hb]

theorem uniform {R : ℝ} (hb : |β| ≤ R) (n : ℕ) :
    (1-θ)*C.horizon D ν θ n β 0 ≤ T.topCost R := by
  have H := T.regular h hS hs hθ n
  have he := H.compare β 0 0 (tangent d).zero_mem 0 (tangent d).zero_mem
  rw [sub_zero,sub_zero,charge,T.H.zero,mul_zero,zero_add] at he
  have ht := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hθ.2.le)
  rw [mul_add,mul_div_cancel₀ _ (sub_pos.mpr hθ.2).ne'] at ht
  unfold topCost
  linarith [T.origin h hS hs hθ n,mul_le_mul_of_nonneg_left hb T.q_nonneg]

theorem bounded (β : ℝ) (x : V d) :
    BddAbove (Set.range (fun n => C.horizon D ν θ n β x)) := by
  refine ⟨T.topCost |β|/(1-θ) + T.K*‖x‖,?_⟩
  rintro _ ⟨n,rfl⟩
  have he := (le_abs_self _).trans (((T.regular h hS hs hθ n).lip β).bound x 0)
  rw [sub_zero] at he
  have h0 : C.horizon D ν θ n β 0 ≤ T.topCost |β|/(1-θ) := by
    rw [le_div_iff₀ (sub_pos.mpr hθ.2),mul_comm]
    exact T.uniform h hS hs hθ le_rfl n
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add_left h0 _)

theorem limit (β : ℝ) (x : V d) :
    Tendsto (fun n => C.horizon D ν θ n β x) atTop (𝓝 (C.infiniteCost D ν β θ x)) :=
  tendsto_atTop_ciSup (T.mono h hS hs hθ β x) (T.bounded h hS hs hθ β x)

theorem infinite : T.Regular θ (fun β => C.infiniteCost D ν β θ) := by
  have he := T.limit h hS hs hθ
  have H := T.regular h hS hs hθ
  refine ⟨fun β x => tendsto_nhds_unique_of_eventuallyEq (he β x) (he β _)
    (Eventually.of_forall fun n => (H n).factor β x),
    fun β x => ge_of_tendsto' (he β x) (fun n => (H n).nonneg β x),?_,?_⟩
  · intro β
    refine ⟨(tangent d).convex,?_⟩
    intro x hx y hy a b ha hb hab
    exact le_of_tendsto_of_tendsto' (he β _)
      (((he β x).const_mul a).add ((he β y).const_mul b))
      (fun n => ((H n).convex β).2 hx hy ha hb hab)
  · intro β γ x hx y hy
    exact le_of_tendsto_of_tendsto' (he β x) ((he γ y).add_const _)
      (fun n => (H n).compare β γ _ hx _ hy)

end TrackingData
end Cut
end Whittle
