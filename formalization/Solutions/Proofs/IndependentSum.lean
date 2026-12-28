/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Convolution
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Root mean square control of sums over a fixed finite index set -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier Support
variable {d : ℕ} {I : Type*} [Fintype I] {μ ν : I → Measure (V d)} {a : ℝ}

def sumLaw (μ : I → Measure (V d)) := (Measure.pi μ).map (fun z => ∑ i, z i)

instance [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (sumLaw μ) :=
  ⟨by rw [sumLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem sum_cf (μ : I → Measure (V d)) [∀ i, IsProbabilityMeasure (μ i)] (t : V d) :
    charFun (sumLaw μ) t = ∏ i, charFun (μ i) t := by
  rw [sumLaw,cf_map (by fun_prop)]
  simp_rw [phase_sum,cf]
  exact integral_fintype_prod_eq_prod (fun _ => phase t)

theorem sum_gauss {S : I → Mat d} (hs : ∀ i, (S i).PosSemidef) :
    sumLaw (fun i => multivariateGaussian 0 (S i)) =
      multivariateGaussian 0 (∑ i, S i) := by
  apply Measure.ext_of_charFun
  funext t
  rw [sum_cf,gaussian_cf (Matrix.posSemidef_sum _ (fun i _ => hs i))]
  simp_rw [fun i => gaussian_cf (hs i) t,← Complex.exp_sum,quad,linear_sum,dot_sum,
    Complex.ofReal_sum,← sum_neg_distrib,← sum_div]

theorem sum_mapped {E : Type*} [MeasurableSpace E] (ρ : I → Measure E)
    [∀ i, IsProbabilityMeasure (ρ i)] {f : E → V d} (hm : Measurable f) :
    (Measure.pi ρ).map (fun z => ∑ i, f (z i)) = sumLaw (fun i => (ρ i).map f) := by
  have h : Measurable (fun z : I → E => fun i => f (z i)) :=
    by fun_prop
  rw [sumLaw,← Measure.pi_map_pi (f := fun _ => f) (fun _ => hm.aemeasurable),
    Measure.map_map (by fun_prop) h]
  rfl

theorem SqBound.sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : I → Ω → V d} (hm : ∀ i, Measurable (f i)) (hb : ∀ i, SqBound P (f i) (a^2)) :
    SqBound P (fun z => ∑ i, f i z) ((Fintype.card I * a)^2) := by
  have hi := integrable_finsetSum univ (fun i _ => (hb i).1)
  apply dominate (by fun_prop) (hi.const_mul (Fintype.card I : ℝ))
  · filter_upwards with z
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun i => ‖f i z‖)
  · rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hb i).1)]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => (hb i).2)) (by positivity))
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact le_of_eq (by ring)

theorem Support.RMS.sum (ha : 0 ≤ a) (h : ∀ i, RMS (μ i) (ν i) a) :
    RMS (sumLaw μ) (sumLaw ν) (Fintype.card I * a) := by
  choose ρ hc hi hu using fun i => (h i).2
  have : ∀ i, IsProbabilityMeasure (ρ i) := fun i => (hc i).1
  let f := fun i (z : I → V d × V d) => (z i).1 - (z i).2
  have hb (i) : SqBound (Measure.pi ρ) (f i) (a^2) :=
    (show SqBound (ρ i) (fun z => z.1-z.2) (a^2) from ⟨hi i,hu i⟩).pull
      (by fun_prop) (measurable_pi_apply _) (measurePreserving_eval ρ i).map_eq
  have hs := SqBound.sum (f := f) (by unfold f; fun_prop) hb
  simp only [f,sum_sub_distrib] at hs
  have h₁ : (fun i => (ρ i).map Prod.fst) = μ := funext fun i => (hc i).2.1
  have h₂ : (fun i => (ρ i).map Prod.snd) = ν := funext fun i => (hc i).2.2
  rw [← h₁,← h₂,← sum_mapped ρ measurable_fst,← sum_mapped ρ measurable_snd]
  exact SqBound.rms (by fun_prop) (by fun_prop) hs (by positivity) le_rfl

end Whittle
