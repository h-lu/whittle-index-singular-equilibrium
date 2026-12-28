/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RegularTest

/-! # Aligning projected Gaussian transitions with bounded changes of the noise -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {g : V d → ℝ} {x y : V d}

def Factors (C : Cut d) (D : Arm d) (g : V d → ℝ) :=
  ∀ x ∈ tangent d, g x = g (C.proj D x)

theorem Factors.eq (hg : C.Factors D g) (hx : x ∈ tangent d)
    (hy : y ∈ tangent d) (he : C.proj D x = C.proj D y) : g x = g y := by
  rw [hg x hx,hg y hy,he]

theorem Singular.reward_proj (h : C.Singular D) (hD : D.Stochastic) (ν β : ℝ) (n : ℕ) :
    C.Factors D (C.rewardIter D ν n β) := by
  induction n with
  | zero =>
    intro x hx
    change dot _ (C.w β x) = dot _ (C.w β (C.proj D x))
    rw [C.w_proj D hx]
  | succ n ih =>
    intro x hx
    rw [reward_succ,Q,Q]
    apply integral_congr_ae
    filter_upwards [(h.centered hD).2.1] with z hz
    exact ih.eq ((tangent d).add_mem (C.f_mem hD β hx) hz)
      ((tangent d).add_mem (C.f_mem hD β (C.proj_tangent D x)) hz)
      (by rw [map_add,map_add,C.proj_f hD hx])

theorem Rank.lift_bound (hr : C.Rank D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : V d, ∃ z ∈ C.noiseSpace D,
      C.proj D z = C.proj D x ∧ ‖z‖ ≤ K*‖x‖ := by
  let T := (C.proj D).toLinearMap.comp (C.noiseSpace D).subtype
  obtain ⟨K,hK,hb⟩ := bounded_lift T
  refine ⟨K,hK,?_⟩
  intro x
  obtain ⟨v,hv⟩ := hr _ (C.proj_mem D x)
  have hp : C.proj D x ∈ T.range := ⟨⟨_,⟨v,rfl⟩⟩,hv⟩
  obtain ⟨z,hz,hn⟩ := hb _ hp
  exact ⟨z.1,z.2,hz,hn.trans (mul_le_mul_of_nonneg_left (C.norm_proj D _) hK)⟩

theorem Rank.minor (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic)
    {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) :
    ∃ σ : Measure (V d), IsFiniteMeasure σ ∧ 0 < σ Set.univ ∧ σ ≤ C.noise D ∧
      (∀ᵐ z ∂σ, ‖z‖ ≤ 1) ∧ ∀ β : ℝ, |β| ≤ R → ∀ x : V d, ‖x‖ ≤ H →
        ∃ s ∈ tangent d, C.proj D (C.f D β x + s) = 0 ∧ σ.map (s + ·) ≤ C.noise D := by
  obtain ⟨K,hK,hb⟩ := hr.lift_bound
  obtain ⟨L,hL,hl⟩ := C.f_bound D
  have hL' := zero_le_one.trans hL
  have ht : 0 ≤ K * (L*(H+R)) := by positivity
  obtain ⟨σ,hf,hp,hu,hσ⟩ := Gaussian.translated_image (h.cov_psd hD) ht
  have hm : σ ≤ C.noise D := by
    have he := hσ 0 (Submodule.zero_mem _) (by rwa [norm_zero])
    rw [show (fun x : V d => 0 + x) = id from funext zero_add,Measure.map_id] at he
    exact he
  refine ⟨σ,hf,hp,hm,hu,?_⟩
  intro β hβ x hx
  have he := hl β 0 x 0
  simp only [f_zero,sub_zero] at he
  obtain ⟨s,hs,hp',hn⟩ := hb (-C.f D β x)
  rw [norm_neg] at hn
  exact ⟨s,C.reachable_mem hD (C.noise_le D hs),by rw [map_add,hp',map_neg,add_neg_cancel],
    hσ _ hs (hn.trans (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left (add_le_add hx hβ) hL')) hK))⟩

end Cut
end Whittle
