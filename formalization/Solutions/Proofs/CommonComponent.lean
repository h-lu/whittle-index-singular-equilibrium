/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WordMinor
public import Solutions.Proofs.InvariantSlice

/-! # Common transition component on compact subsets of the invariant slice -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {y z : V d} {n : ℕ} {β r L : ℝ}

theorem Singular.common_back (h : C.Singular D) (hS : D.Standard) (hL : 0 ≤ L)
    (hl : ∀ β x y, ‖C.f D β x - C.f D β y‖ ≤ L * ‖x-y‖)
    (hz : z ∈ C.noiseSpace D) (hc : C.common D β n (L*r+1) (C.f D β y + z)) :
    C.common D β (n+1) r y := by
  obtain ⟨η,hp,hm⟩ := hc
  let B := Metric.ball z 1
  have hn : 0 < C.noise D B := gaussian_ball (h.cov_psd hS.1) z hz 1 zero_lt_one
  refine ⟨C.noise D B • η,?_,?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_pos hn.ne' hp.ne'
  intro x hx he
  apply Measure.le_iff.mpr
  intro s hs
  rw [smul_apply,smul_eq_mul,mul_comm,C.trans_succ D β n x hs]
  have hb : (∫⁻ _ in B, η s ∂C.noise D) = η s * C.noise D B := by
    rw [lintegral_const,Measure.restrict_apply_univ]
  rw [← hb]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := B)) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (h.noise_range hS.1)] with q hq hq'
  apply hm
  · rw [add_sub_add_comm]
    exact (C.reachable D).add_mem (h.reachable_sub hS β hx)
      (C.noise_le D (Submodule.sub_mem _ hq' hz))
  · rw [add_sub_add_comm]
    rw [Metric.mem_ball,dist_eq_norm] at hq
    exact (norm_add_le _ _).trans (add_le_add
      ((hl _ _ _).trans (mul_le_mul_of_nonneg_left he hL)) hq.le)

theorem Singular.common_delay (h : C.Singular D) (hS : D.Standard) (β : ℝ)
    (k : ℕ) (hr : 0 ≤ r) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y, C.arrivals D β k x y →
      ∀ n, C.common D β n R y → C.common D β (n+k) r x := by
  induction k generalizing r with
  | zero =>
    refine ⟨r,hr,?_⟩
    intro x y hxy n ht
    exact (show x = y from hxy).symm ▸ ht
  | succ k ih =>
    obtain ⟨L,hL,hl⟩ := C.f_bound_same D
    have hL' : 0 ≤ L := zero_le_one.trans hL
    obtain ⟨R,hR,hb⟩ := ih (r := L*r+1) (by positivity)
    refine ⟨R,hR,?_⟩
    intro x y hxy n ht
    obtain ⟨z,hz,hy⟩ := hxy
    exact h.common_back hS hL' hl hz (hb _ y hy n ht)

theorem Singular.common (h : C.Singular D) (hS : D.Standard) (β : ℝ) (hr : 0 ≤ r) (x : V d) :
    ∃ n : ℕ, 0 < n ∧ C.common D β n r x := by
  obtain ⟨m,hd⟩ := h.delay hS
  obtain ⟨R,hR,hb⟩ := h.common_delay hS β (m+1) hr
  obtain ⟨w,M,hw⟩ := h.common_word hS.1 β hR
  obtain ⟨y,hy,hs⟩ := prescribe hd β M w x
  exact ⟨w.length+(m+1),by omega,hb _ _ hy _ (hw y hs)⟩

end Cut

theorem Proofs.commonComponent : CommonComponentGoal := by
  intro d D C hS h hu
  refine ⟨h.half hS hu,fun β => ⟨C.slice D β,C.slice_closed D β,C.slice_nonempty D β,
    C.slice_sub hS β,fun _ hI => h.slice_ae hS hu hI,?_⟩⟩
  intro K hK ht
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (C.origin D β)
  obtain ⟨n,hn,η,hp,he⟩ := h.common hS β (le_max_right r 0) (C.origin D β)
  refine ⟨n,η,hn,hp,?_⟩
  intro x hx
  have he' := Metric.mem_closedBall.mp (hr hx)
  rw [dist_eq_norm] at he'
  exact he x (ht hx) (he'.trans (le_max_left _ _))

end Whittle
