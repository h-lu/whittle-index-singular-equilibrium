/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianSmoothing

/-! # Local smoothing on observable coordinates under the rank hypothesis -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {M R : ℝ}

theorem Factors.projected_integral {g : V d → ℝ} (hg : C.Factors D g)
    (h : C.Singular D) (hD : D.Stochastic) (β : ℝ) {x : V d} (hx : x ∈ tangent d) :
    C.Q D β g x = ∫ z, g (C.proj D (C.f D β x+z)) ∂C.noise D := by
  apply integral_congr_ae
  filter_upwards [(h.centered hD).2.1] with z hz
  exact hg _ ((tangent d).add_mem (C.f_mem hD β hx) hz)

theorem Rank.local_smooth (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic)
    (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ g : V d → ℝ, C.Factors D g →
      Continuous (fun x => g (C.proj D x)) → (∀ x ∈ tangent d, |g x| ≤ M*(1+‖x‖)) →
      ∀ β : ℝ, |β| ≤ R → ∀ x ∈ tangent d, ∀ y ∈ tangent d, A * ‖x-y‖ ≤ 1 →
      |C.Q D β g x - C.Q D β g y| ≤ B * (1+‖y‖) * ‖x-y‖ := by
  obtain ⟨K,hK,hk⟩ := hr.source_lift h hD
  obtain ⟨J,hJ,hj⟩ := C.smooth_estimate D hM
  obtain ⟨L,hL,hl⟩ := C.f_bound D
  have hp := zero_le_one.trans hL
  refine ⟨K*L,J*(1+L*(1+R))*(K*L),by positivity,by positivity,?_⟩
  intro g hg hc ht β hb x hx y hy hxy
  obtain ⟨u,he,hn⟩ := hk (C.f D β x - C.f D β y)
  have hu : ‖u‖ ≤ K*L*‖x-y‖ := by
    have hv := hl β β x y
    rw [sub_self,abs_zero,add_zero] at hv
    rw [mul_assoc]
    exact hn.trans (mul_le_mul_of_nonneg_left hv hK)
  have hg' (v : V d) : |g (C.proj D v)| ≤ M*(1+‖v‖) :=
    (ht _ (C.proj_tangent D _)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (C.norm_proj D _) _) hM)
  rw [hg.projected_integral h hD β hx,hg.projected_integral h hD β hy]
  have he' := hj _ hc hg' (C.f D β x) (C.f D β y) u (hu.trans hxy) (by
    intro z
    simp only [map_add,he,map_sub,add_sub_cancel])
  have hv : 1 + ‖C.f D β y‖ ≤ (1+L*(1+R))*(1+‖y‖) := by
    have hf := hl β 0 y 0
    rw [f_zero,sub_zero,sub_zero,sub_zero] at hf
    have hm := hf.trans (mul_le_mul_of_nonneg_left (add_le_add_right hb _) hp)
    nlinarith [norm_nonneg y,mul_nonneg (mul_nonneg hp hR) (norm_nonneg y)]
  exact he'.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hv hJ) hu (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

end Cut
end Whittle
