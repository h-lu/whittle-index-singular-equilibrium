/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianDensity

/-! # A surjective image of standard noise is an invertible Gaussian transform -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Gaussian
variable {d k : ℕ}

theorem section_law (K : Submodule ℝ (V d)) :
    (stdGaussian (V d)).map K.orthogonalProjectionOnto = stdGaussian K := by
  apply Measure.ext_of_charFun
  funext t
  have he : charFun ((stdGaussian (V d)).map K.orthogonalProjectionOnto) t =
      charFun (stdGaussian (V d)) (t:V d) := by
    rw [charFun_apply,charFun_apply,integral_map
      K.orthogonalProjectionOnto.continuous.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    have ht : inner ℝ (K.orthogonalProjectionOnto x) t = inner ℝ x (t:V d) := by
      change inner ℝ (K.starProjection x) (t:V d) = _
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr t.property]
    rw [ht]
  rw [he,charFun_stdGaussian,charFun_stdGaussian]
  rfl

theorem section_equiv {L : V d →L[ℝ] V k} (hL : Function.Surjective L) :
    ∃ T : (LinearMap.ker L.toLinearMap)ᗮ ≃L[ℝ] V k,
      ∀ x, L x = T ((LinearMap.ker L.toLinearMap)ᗮ.orthogonalProjectionOnto x) := by
  let W := LinearMap.ker L.toLinearMap
  let K := Wᗮ
  let F := L.toLinearMap.comp K.subtype
  have he (x) : L x = F (K.orthogonalProjectionOnto x) := by
    have hx : x-K.starProjection x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
    rw [show Kᗮ = W from W.orthogonal_orthogonal] at hx
    exact sub_eq_zero.mp ((map_sub L _ _).symm.trans (show L (x-K.starProjection x) = 0 from hx))
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have hm : (z : V d) ∈ W ⊓ Wᗮ := ⟨hz,z.property⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hm
    exact Subtype.ext (show (z : V d) = 0 from hm)
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x,rfl⟩ := hL y
    exact ⟨_,(he x).symm⟩
  exact ⟨(LinearEquiv.ofBijective F ⟨hi,hs⟩).toContinuousLinearEquiv,he⟩

theorem invertible {L : V d →L[ℝ] V k} (hL : Function.Surjective L) :
    ∃ T : V k ≃L[ℝ] V k, (stdGaussian (V d)).map L = (stdGaussian (V k)).map T := by
  obtain ⟨F,hF⟩ := section_equiv hL
  let K := (LinearMap.ker L.toLinearMap)ᗮ
  have hd : Module.finrank ℝ K = k := F.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  let U : K ≃ₗᵢ[ℝ] V k := ((stdOrthonormalBasis ℝ K).reindex (finCongr hd)).repr
  let T := U.symm.toContinuousLinearEquiv.trans F
  refine ⟨T,?_⟩
  rw [← stdGaussian_map U,Measure.map_map T.continuous.measurable U.continuous.measurable,
    show (⇑T ∘ U) = ⇑F from funext fun x => congrArg F (U.symm_apply_apply x),
    ← section_law,Measure.map_map F.continuous.measurable
      K.orthogonalProjectionOnto.continuous.measurable]
  exact congrArg (fun g => (stdGaussian (V d)).map g) (funext hF)

end Gaussian
end Whittle
