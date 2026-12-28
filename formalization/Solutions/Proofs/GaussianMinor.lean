/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianDensity
public import Solutions.Proofs.BoundedLift

/-! # Minorization of linear Gaussian images under bounded shifts in the range -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open MatrixOrder
namespace Gaussian
variable {d : ℕ} {I : Type*} [Fintype I]

theorem linear_shifts (T : (I → ℝ) →ₗ[ℝ] V d) {R : ℝ} (hr : 0 ≤ R) :
    ∃ σ : Measure (V d), IsFiniteMeasure σ ∧ 0 < σ Set.univ ∧
      (∀ᵐ x ∂σ, ‖x‖ ≤ 1) ∧ ∀ v ∈ T.range, ‖v‖ ≤ R →
        σ.map (v + ·) ≤ (Measure.pi (fun _ => gaussianReal 0 1)).map T := by
  have hc := T.continuous_of_finiteDimensional
  obtain ⟨K,hK,hb⟩ := bounded_lift T
  obtain ⟨r,hp,hl⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) 1 zero_lt_one
  obtain ⟨τ,hf,ht,hn,hs⟩ := translated (I := I) (r/2) (half_pos hp) (mul_nonneg hK hr)
  refine ⟨τ.map T,inferInstance,?_,?_,?_⟩
  · rwa [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ]
  · rw [ae_map_iff hc.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet]
    filter_upwards [hn] with x hx
    have he := hl (x := x) (by rw [dist_zero_right]; linarith)
    rw [map_zero,dist_zero_right] at he; exact he.le
  · intro v hv hR
    obtain ⟨u,rfl,hu⟩ := hb v hv
    have he := Measure.map_mono (hs u (hu.trans (mul_le_mul_of_nonneg_left hR hK))) hc.measurable
    have hu' : Measurable (u + ·) := measurable_const.add measurable_id
    have ht' : Measurable (T u + ·) := measurable_const.add measurable_id
    rw [Measure.map_map hc.measurable hu'] at he
    rw [Measure.map_map ht' hc.measurable]
    simpa only [Function.comp_def,map_add] using he

def sourceMap (S : Mat d) : (State d → ℝ) →ₗ[ℝ] V d :=
  (linear (CFC.sqrt S)).comp (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap

theorem sourceLaw (S : Mat d) :
    (Measure.pi (fun _ => gaussianReal 0 1)).map (sourceMap S) = multivariateGaussian 0 S := by
  rw [gaussian_map,← map_pi_eq_stdGaussian,
    Measure.map_map (linear _).continuous_of_finiteDimensional.measurable
      (show Measurable (WithLp.toLp 2 (V := State d → ℝ)) from by fun_prop)]
  rfl

theorem sourceRange {S : Mat d} (hs : S.PosSemidef) :
    (sourceMap S).range = (linear S).range := by
  rw [sqrt_range hs]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨WithLp.toLp 2 v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v.ofLp,rfl⟩

theorem translated_image {S : Mat d} (hs : S.PosSemidef) {R : ℝ} (hr : 0 ≤ R) :
    ∃ σ : Measure (V d), IsFiniteMeasure σ ∧ 0 < σ Set.univ ∧
      (∀ᵐ x ∂σ, ‖x‖ ≤ 1) ∧ ∀ v ∈ (linear S).range, ‖v‖ ≤ R →
        σ.map (v + ·) ≤ multivariateGaussian 0 S := by
  have ht := linear_shifts (sourceMap S) hr
  rwa [sourceRange hs,sourceLaw] at ht

end Gaussian
end Whittle
