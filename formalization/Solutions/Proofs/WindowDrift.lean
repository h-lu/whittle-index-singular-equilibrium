/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LiftAttainment

/-! # Polynomial Lyapunov weights for the second-order equation on a parameter window -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}

namespace Cut

structure WindowDrift (C : Cut d) (D : Arm d) (ν R : ℝ) (i : Branch)
    (W : ℝ → V d → ℝ) (φ : V d → ℝ) (M a : ℝ) : Prop where
  pos : 0 < M
  rate : 0 ≤ a
  lt : a < 1
  int : Integrable φ (C.noise D)
  nn : ∀ z, 0 ≤ φ z
  lower : ∀ β, |β| ≤ R → ∀ x ∈ tangent d, (1+‖x‖)^(growth i) ≤ M * W β x
  upper : ∀ β, |β| ≤ R → ∀ x ∈ tangent d, W β x ≤ M * (1+‖x‖)^(growth i)
  step : ∀ β, |β| ≤ R → ∀ x ∈ tangent d, ∀ z ∈ tangent d,
    ∃ v ∈ tangent d, C.proj D v = C.nextY D ν β i (C.proj D x) z ∧
      W β v ≤ a * W β x + φ z

theorem noise_power (C : Cut d) (D : Arm d) (k : ℕ) :
    Integrable (fun z => (1+‖z‖)^k) (C.noise D) := by
  refine (polynomial_test (k := k) (M := 1)
    (show Continuous (fun z : V d => (1+‖z‖)^k) by fun_prop) zero_le_one ?_ _).integrable
  intro x
  rw [Real.norm_of_nonneg (by positivity),one_mul]

end Cut

namespace Support.BranchData

theorem optimal_weight (H : BranchData C D ν .optimum) (hR : 0 < R) :
    ∃ W φ M a, C.WindowDrift D ν R .optimum W φ M a := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  obtain ⟨b,v,M,r,_,hM,hr,hr',hs⟩ := T.drift H.2.1 H.1 H.2.2.2 hR
  refine ⟨fun β => lyapunov C D ν β b v,fun z => M*(1+‖z‖),M,r,hM,hr.le,hr',
    ((integrable_const _).add (C.noise_int D)).const_mul _,fun _ => by positivity,?_,?_,?_⟩
  · intro β hβ x hx
    rw [growth,pow_one,mul_comm M]
    exact (div_le_iff₀ hM).mp ((hs _ hβ).lower x hx)
  · intro β hβ x hx
    rw [growth,pow_one]
    exact (hs _ hβ).upper x hx
  intro β hβ x hx z hz
  obtain ⟨u,hu⟩ := (H.face_info β (C.proj_mem D x)).1
  have ht : u ∈ C.minimizers D ν β x := by
    rw [(T.optimal H.2.1 H.1 H.2.2.2 β).minima_projection H.2.1 H.1.1 hx]
    exact hu
  exact ⟨C.drift D x u + z,(tangent d).add_mem (C.drift_mem H.1.1 hx _) hz,
    by rw [map_add,Cut.nextY,H.mean_face hx hu],(hs _ hβ).arrival H.1.1 hx ht hz⟩

theorem priority_weight (H : BranchData C D ν .priority) (hR : 0 < R) :
    ∃ W φ M a, C.WindowDrift D ν R .priority W φ M a := by
  obtain ⟨k,L,P,a,hg⟩ := H.2.1.gauge H.1 H.2.2.2.1
  have hL := hg.Lip
  have hP := hg.beta
  have ha := hg.nonneg
  have hd : 0 < 1-a := sub_pos.mpr hg.lt
  let t := (1+P*(1+R))/(1-a)
  have he : (1-a)*t = 1+P*(1+R) := mul_div_cancel₀ _ hd.ne'
  let w := fun x => 1 + C.gauge D k x
  have hl (x) : 1+‖x‖ ≤ w x := add_le_add le_rfl (hg.lower x)
  have hp (x) : 0 ≤ w x := (by positivity : 0 ≤ 1+‖x‖).trans (hl x)
  refine ⟨fun _ x => (w x)^2,fun z => ((1-a)*t^2)*(1+‖z‖)^2,L^2,a,by positivity,
    ha,hg.lt,(C.noise_power D 2).const_mul _,fun _ => by positivity,?_,?_,?_⟩
  · intro _ _ x _
    rw [growth]
    exact (pow_le_pow_left₀ (by positivity) (hl x) _).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL))
  · intro _ _ x _
    rw [growth,← mul_pow]
    exact pow_le_pow_left₀ (hp x) (by unfold w; linarith [hg.upper x]) _
  intro β hβ x hx z hz
  let y := C.f D β x + z
  refine ⟨y,(tangent d).add_mem (C.f_mem H.1.1 β hx) hz,?_,?_⟩
  · unfold y
    rw [map_add,Cut.nextY,Cut.priority_mean,C.proj_f H.1.1 hx]
  let u := t*(1+‖z‖)
  have hb : w y ≤ a*w x + (1-a)*u := by
    unfold y u w
    rw [← mul_assoc (1-a),he]
    have h0 := zero_le_one.trans hP
    linarith only [hg.perturbed x hx β z,ha,h0,norm_nonneg z,
      mul_le_mul_of_nonneg_left hβ h0,mul_nonneg (mul_nonneg h0 hR.le) (norm_nonneg z)]
  refine (pow_le_pow_left₀ (hp y) hb 2).trans ?_
  have ht := mul_nonneg (mul_nonneg ha hd.le) (sq_nonneg (w x-u))
  rw [show (1-a)*t^2*(1+‖z‖)^2 = (1-a)*u^2 by unfold u; ring]
  linarith only [ht]

theorem weight (H : BranchData C D ν i) (hR : 0 < R) :
    ∃ W φ M a, C.WindowDrift D ν R i W φ M a := by
  cases i with
  | priority => exact H.priority_weight hR
  | optimum => exact H.optimal_weight hR

end Support.BranchData
end Whittle
