/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Solutions.Proofs.GramianSeries

/-! # Support and moments of a possibly singular centered Gaussian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open MatrixOrder Support
variable {d : ℕ} {S : Mat d}

/-- A symmetric square root loses exactly the directions lost by the covariance. -/
theorem sqrt_range (hs : S.PosSemidef) :
    LinearMap.range (linear S) = LinearMap.range (linear (CFC.sqrt S)) := by
  have hroot := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have eq (x : V d) : linear S x = linear (CFC.sqrt S) (linear (CFC.sqrt S) x) := by
    rw [← linear_mul,CFC.sqrt_mul_sqrt_self _ hs.nonneg]
  have hk : LinearMap.ker (linear S) = LinearMap.ker (linear (CFC.sqrt S)) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,eq]
    constructor
    · intro hx
      rw [← inner_self_eq_zero (𝕜 := ℝ),← dot_inner,psd_symm hroot, hx,dot_inner,inner_zero_right]
    · intro hx
      rw [hx,map_zero]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(eq x).symm⟩
  · have ht := (linear S).finrank_range_add_finrank_ker
    rw [hk] at ht
    exact Nat.add_right_cancel (ht.trans (linear (CFC.sqrt S)).finrank_range_add_finrank_ker.symm)

theorem normal_open : (gaussianReal 0 1).IsOpenPosMeasure := by
  constructor
  intro U ho hu hz
  exact (ho.measure_pos volume hu).ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero hz)

theorem std_open (d : ℕ) : (stdGaussian (V d)).IsOpenPosMeasure := by
  let := normal_open
  constructor
  rintro U ho ⟨x,hx⟩
  rw [← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop) ho.measurableSet]
  refine ((ho.preimage (show Continuous (WithLp.toLp 2 (V := State d → ℝ))
    from by fun_prop)).measure_pos (Measure.pi (fun _ : State d => gaussianReal 0 1)) ?_).ne'
  exact ⟨x.ofLp,hx⟩

theorem gaussian_map (S : Mat d) :
    multivariateGaussian 0 S = (stdGaussian (V d)).map (linear (CFC.sqrt S)) := by
  simp only [multivariateGaussian,zero_add]
  rfl

theorem gaussian_range (hs : S.PosSemidef) :
    carriedBy (LinearMap.range (linear S)) (multivariateGaussian 0 S) := by
  rw [gaussian_map,sqrt_range hs]
  let L := linear (CFC.sqrt S)
  have hm : MeasurableSet (Set.range L) := L.range.isClosed_of_finiteDimensional.measurableSet
  exact ae_map_mem_range hm L.continuous_of_finiteDimensional.aemeasurable

theorem ball_map {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} {μ : Measure X} [μ.IsOpenPosMeasure]
    (hc : Continuous f) {z : Y} (hz : z ∈ Set.range f) {r : ℝ} (hr : 0 < r) :
    0 < μ.map f (Metric.ball z r) := by
  rw [Measure.map_apply hc.measurable measurableSet_ball]
  obtain ⟨x,rfl⟩ := hz
  have hn : (f ⁻¹' Metric.ball (f x) r).Nonempty := ⟨x,Metric.mem_ball_self hr⟩
  exact IsOpen.measure_pos μ (Metric.isOpen_ball.preimage hc) hn

theorem gaussian_ball (hs : S.PosSemidef) (z : V d) (hz : z ∈ LinearMap.range (linear S))
    (r : ℝ) (hr : 0 < r) : 0 < multivariateGaussian 0 S (Metric.ball z r) := by
  have := std_open d
  have hc := (linear (CFC.sqrt S)).continuous_of_finiteDimensional
  rw [gaussian_map]
  rw [sqrt_range hs] at hz
  exact ball_map hc hz hr

theorem gaussian_centered (hs : S.PosSemidef) (ht : ∀ x, linear S x ∈ tangent d) :
    centeredCov (multivariateGaussian 0 S) S := by
  refine ⟨inferInstance,?_,(memLp_two_iff_integrable_sq_norm
    (show AEStronglyMeasurable id (multivariateGaussian 0 S) from by fun_prop)).mp
    IsGaussian.memLp_two_id,integral_id_multivariateGaussian,?_⟩
  · filter_upwards [gaussian_range hs] with x hx
    obtain ⟨y,rfl⟩ := hx
    exact ht y
  · intro i j
    have h2 (k : State d) : MemLp (fun x : V d => x k) 2 (multivariateGaussian 0 S) :=
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).continuousLinearMap_comp
        (EuclideanSpace.proj (𝕜 := ℝ) k)
    have h0 (k : State d) : ∫ x, x k ∂(multivariateGaussian 0 S) = 0 := by
      change ∫ x, EuclideanSpace.proj k x ∂(multivariateGaussian 0 S) = 0
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian,map_zero]
    rw [← covariance_eval_multivariateGaussian (μ := 0) hs,covariance_eq_sub (h2 i) (h2 j),
      h0 i,zero_mul,sub_zero]
    rfl

end Whittle
