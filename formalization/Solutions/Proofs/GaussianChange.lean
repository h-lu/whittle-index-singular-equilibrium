/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianSection

/-! # Positive smooth volume densities of surjective Gaussian images -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
open Finset
open scoped ContDiff
namespace Gaussian
variable {d k : ℕ}

theorem push_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (fun x => ENNReal.ofReal (g (f x)))).map f =
      (μ.map f).withDensity (fun y => ENNReal.ofReal (g y)) := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs hg.ennreal_ofReal hf]

theorem std_density :
    stdGaussian (V k) = volume.withDensity
      (fun x : V k => ENNReal.ofReal (density x.ofLp)) := by
  have h := PiLp.volume_preserving_toLp (State k)
  have hg : Continuous (fun x : V k => density x.ofLp) :=
    density_cont.comp (PiLp.continuous_ofLp 2 _)
  have he := push_density volume h.measurable hg.measurable
  rw [h.map_eq] at he
  rw [← map_pi_eq_stdGaussian,density_eq]
  exact he

theorem density_norm (x : V k) :
    density x.ofLp = ((Real.sqrt (2*Real.pi))⁻¹)^k * exp (-‖x‖^2/2) := by
  simp only [density,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,← Real.exp_sum,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,← sum_div,sum_neg_distrib]

theorem invertible_density (T : V k ≃L[ℝ] V k) :
    ∃ a : ℝ, 0 < a ∧ (stdGaussian (V k)).map T = volume.withDensity
      (fun z => ENNReal.ofReal (a * exp (-‖T.symm z‖^2/2))) := by
  let J := |(LinearMap.det T.toLinearEquiv.toLinearMap)⁻¹|
  have hp : 0 < J := abs_pos.mpr (inv_ne_zero T.toLinearEquiv.isUnit_det'.ne_zero)
  have hv : (volume : Measure (V k)).map T = ENNReal.ofReal J • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.toLinearEquiv.isUnit_det'.ne_zero
  let g := fun z : V k => density (T.symm z).ofLp
  have hg : Continuous g := density_cont.comp ((PiLp.continuous_ofLp 2 _).comp T.symm.continuous)
  have he := push_density volume T.continuous.measurable hg.measurable
  have hf : ∀ x, g (T x) = density x.ofLp := fun x => by simp [g]
  simp_rw [hf] at he
  refine ⟨J*((Real.sqrt (2*Real.pi))⁻¹)^k,by positivity,?_⟩
  rw [std_density,he,hv,withDensity_smul_measure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,g,density_norm,mul_assoc,ENNReal.ofReal_mul hp.le]

theorem image_density {L : V d →L[ℝ] V k} (hL : Function.Surjective L) :
    ∃ (a : ℝ) (T : V k ≃L[ℝ] V k), 0 < a ∧ (stdGaussian (V d)).map L =
      volume.withDensity (fun z => ENNReal.ofReal (a * exp (-‖T z‖^2/2))) := by
  obtain ⟨B,hB⟩ := invertible hL
  obtain ⟨a,ha,he⟩ := invertible_density B
  exact ⟨a,B.symm,ha,hB.trans he⟩

theorem density_int {μ : Measure (V k)} [IsFiniteMeasure μ] {g : V k → ℝ}
    (hm : Continuous g) (hp : ∀ x, 0 < g x) (he : μ = volume.withDensity
      (fun x => ENNReal.ofReal (g x))) : Integrable g := by
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => (hp x).le)).mpr ?_⟩
  have h := measure_lt_top μ Set.univ
  rwa [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h

end Gaussian
end Whittle
