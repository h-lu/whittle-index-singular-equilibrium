/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AffineMinor

/-! # A common measure for nearby starts in a translate of the reachable subspace -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {β r : ℝ} {w : List Bool}

theorem lowerLaw.nil (C : Cut d) (D : Arm d) (β r : ℝ) (y : V d) :
    C.lowerLaw D β [] r y (Measure.dirac y) := by
  intro x _ v hv _
  rw [variations,Submodule.mem_bot] at hv
  subst v
  simp only [propagate,LinearMap.id_apply,add_zero,shiftLaw,trans,List.length_nil,
    Function.iterate_zero_apply,Measure.map_dirac,sub_add_cancel,le_refl]

theorem Singular.lower_sequence (h : C.Singular D) (hD : D.Stochastic)
    (β : ℝ) (w : List Bool) (hr : 0 ≤ r) :
    ∃ M : ℝ, ∀ y, C.signs D β M w y → ∃ η : Measure (V d),
      IsFiniteMeasure η ∧ 0 < η Set.univ ∧ C.lowerLaw D β w r y η := by
  induction w generalizing r with
  | nil => exact ⟨0,fun y _ => ⟨Measure.dirac y,inferInstance,by simp,lowerLaw.nil _ _ _ _ _⟩⟩
  | cons a w ih =>
    obtain ⟨K,hK,hb⟩ := bounded_sum_lift (C.propagate D w) (C.noiseSpace D) (C.variations D w)
    obtain ⟨L,hL,hl⟩ := C.f_bound_same D
    have hL' : 0 ≤ L := le_trans zero_le_one hL
    obtain ⟨M,hM⟩ := ih (r := L*r + (K*r+1)) (by positivity)
    refine ⟨max (‖C.H‖*r) M,?_⟩
    intro y hsign
    obtain ⟨hs,z,hz,ht⟩ := hsign
    obtain ⟨η,he,hp,hn⟩ := hM _ (signs_mono ht (le_max_right _ _))
    obtain ⟨σ,hf,hq,hu,hv⟩ := Gaussian.translated_image (h.cov_psd hD)
      (show 0 ≤ ‖z‖ + K*r by positivity)
    exact ⟨_,inferInstanceAs (IsFiniteMeasure (mixLaw (C.propagate D w) σ η)),mix_pos _ hq hp,
      lowerLaw.cons hK hb hL' hl hr (side_mono hs (le_max_left _ _)) hz hn hu hv⟩

def common (C : Cut d) (D : Arm d) (β : ℝ) (n : ℕ) (r : ℝ) (y : V d) :=
  ∃ η : Measure (V d), 0 < η Set.univ ∧
    ∀ x, x-y ∈ C.reachable D → ‖x-y‖ ≤ r → η ≤ C.trans D β n x

theorem Singular.common_word (h : C.Singular D) (hD : D.Stochastic)
    (β : ℝ) (hr : 0 ≤ r) :
    ∃ (w : List Bool) (M : ℝ), ∀ y, C.signs D β M w y → C.common D β w.length r y := by
  obtain ⟨w,hw⟩ := C.maximal_word D
  obtain ⟨P,hP,hb⟩ := linear_bound (C.propagate D w)
  obtain ⟨M,hM⟩ := h.lower_sequence hD β w (show 0 ≤ r + P*r by positivity)
  refine ⟨w,M,?_⟩
  intro y hs
  obtain ⟨η,_,hp,hn⟩ := hM y hs
  refine ⟨η,hp,?_⟩
  intro x hx he
  have hu : C.propagate D w (x-y) ∈ C.variations D w := hw ⟨_,hx,rfl⟩
  have ht := hn x (he.trans (le_add_of_nonneg_right (by positivity))) _
    (Submodule.neg_mem _ hu)
    (by
      rw [norm_neg]
      exact ((hb _).trans (mul_le_mul_of_nonneg_left he hP)).trans (le_add_of_nonneg_left hr))
  rwa [add_neg_cancel,shiftLaw_zero] at ht

end Cut
end Whittle
