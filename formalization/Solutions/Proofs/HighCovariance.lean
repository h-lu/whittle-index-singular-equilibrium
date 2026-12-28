/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighCoordinates
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Exact covariance of the success indicator and the row mean statistic -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
open scoped NNReal
abbrev highNoise : Measure ℝ := gaussianReal 0 (19/125)
abbrev rowNoise : Measure ℝ := gaussianReal 0 (1/125)
abbrev fullNoise : Measure ℝ := gaussianReal 0 (4/25)
abbrev innovations := cut.noise arm

theorem statistic_cov (v w : V 4) :
    cov[fun x => dot v x, fun x => dot w x; innovations] = dot v (linear (cut.cov arm) w) := by
  simp only [dot_inner v,dot_inner w]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,innovations,Cut.noise,
    covarianceBilin_multivariateGaussian (singular.cov_psd stochastic),← dot_inner]
  rfl

theorem statistic_law (v : V 4) {a : ℝ≥0} (ha : dot v (linear (cut.cov arm) v) = a) :
    innovations.map (fun x => dot v x) = gaussianReal 0 a := by
  have hv : Var[fun x => dot v x; innovations] = a := by
    rw [← covariance_self,statistic_cov,ha]
    simp only [dot_inner]
    fun_prop
  have he : (fun x => dot v x) = ⇑(innerSL ℝ v) := by ext; rw [dot_inner]; rfl
  rw [he] at hv ⊢
  rw [IsGaussian.map_eq_gaussianReal,ContinuousLinearMap.integral_comp_id_comm
    IsGaussian.integrable_id,(singular.centered stochastic).2.2.2.1,map_zero,hv,
    Real.toNNReal_coe]

theorem high_variance :
    dot (e 0) (linear (cut.cov arm) (e 0)) = 19/125 := by
  rw [e_dot,Cut.cov,linear_sum]
  norm_num [vsum_apply,linear_smul,cat_apply,Fin.sum_univ_four,Arm.row_apply,entry,cut,
    Cut.high,e_apply,active,passive]

theorem cross_covariance :
    dot (e 0) (linear (cut.cov arm) eta) = 0 := by
  rw [e_dot,Cut.cov,linear_sum]
  simp only [vsum_apply,linear_smul,PiLp.smul_apply,smul_eq_mul,cat_apply,eta_row]
  simp [eta]

theorem row_variance :
    dot eta (linear (cut.cov arm) eta) = 1/125 := by
  rw [Cut.cov,linear_sum,dot]
  simp only [vsum_apply,linear_smul,PiLp.smul_apply,smul_eq_mul,cat_apply,eta_row]
  norm_num [Fin.sum_univ_four,Arm.row_apply,entry,cut,Cut.high,eta,pB,pC,active,passive]

theorem coord_law : innovations.map coord = highNoise.prod rowNoise := by
  let L := (innerSL ℝ (e (d := 4) 0)).prod (innerSL ℝ eta)
  have hg : HasGaussianLaw (fun x => (dot (e 0) x, dot eta x)) innovations := by
    simp only [dot_inner]
    change HasGaussianLaw L innovations
    exact IsGaussian.hasGaussianLaw L.continuous.aemeasurable
  have hi := hg.indepFun_of_covariance_eq_zero ((statistic_cov (e 0) eta).trans cross_covariance)
  have hm (v : V 4) : Measurable (fun x => dot v x) := by simp only [dot_inner]; fun_prop
  have he := hi.map_prod_eq_prod_map_map (hm _).aemeasurable (hm _).aemeasurable
  rw [statistic_law (e 0) (a := 19/125) (by push_cast; exact high_variance),
    statistic_law eta (a := 1/125) (by push_cast; exact row_variance)] at he
  simp only [e_dot] at he
  exact he

end Variance
end Whittle
