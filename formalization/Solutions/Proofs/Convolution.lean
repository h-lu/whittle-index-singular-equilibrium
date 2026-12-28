/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CouplingGlue
public import Solutions.Proofs.FourierTests

/-! # Couplings under independent addition and Lipschitz images -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Whittle.Fourier
variable {d : ℕ} {μ ν σ τ : Measure (V d)} {a b : ℝ}

def plusLaw (μ ν : Measure (V d)) := (μ.prod ν).map (fun z => z.1+z.2)

instance [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (plusLaw μ ν) :=
  ⟨by rw [plusLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem plus_cf (μ ν : Measure (V d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : V d) : charFun (plusLaw μ ν) t = charFun μ t * charFun ν t := by
  rw [plusLaw,cf_map (by fun_prop),cf,cf]
  simp_rw [phase_add]
  exact integral_prod_mul _ _

theorem plus_gauss {A B : Mat d} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    plusLaw (multivariateGaussian 0 A) (multivariateGaussian 0 B) =
      multivariateGaussian 0 (A+B) := by
  apply Measure.ext_of_charFun
  funext t
  rw [plus_cf,gaussian_cf ha,gaussian_cf hb,gaussian_cf (ha.add hb),← Complex.exp_add,
    quad,quad,quad,linear_add,dot_add,Complex.ofReal_add]
  congr 1
  ring

theorem sum_pair {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ρ : Measure Ω) (η : Measure Ξ) [SFinite η] {F : Ω → V d} {G : Ξ → V d}
    (hf : Measurable F) (hg : Measurable G) :
    (ρ.prod η).map (fun z => F z.1 + G z.2) = plusLaw (ρ.map F) (η.map G) := by
  rw [plusLaw,Measure.map_prod_map _ _ hf hg,Measure.map_map (by fun_prop) (hf.prodMap hg)]
  rfl

namespace Support.RMS

theorem plus (h : RMS μ ν a) (g : RMS σ τ b) :
    RMS (plusLaw μ σ) (plusLaw ν τ) (2*(a+b)) := by
  obtain ⟨ha,ρ,⟨hp,hμ,hν⟩,hi,hu⟩ := h
  obtain ⟨hb,η,⟨hq,hσ,hτ⟩,hj,hv⟩ := g
  let f := fun z : V d × V d => z.1-z.2
  have hm : Measurable f := by unfold f; fun_prop
  have h₁ : SqBound (ρ.prod η) (fun z => f z.1) (a^2) :=
    (show SqBound ρ f (a^2) from ⟨hi,hu⟩).pull hm measurable_fst Measure.fst_prod
  have h₂ : SqBound (ρ.prod η) (fun z => f z.2) (b^2) :=
    (show SqBound η f (b^2) from ⟨hj,hv⟩).pull hm measurable_snd Measure.snd_prod
  have hs := h₁.add h₂ (by unfold f; fun_prop)
  have he (z : (V d × V d) × V d × V d) :
      f z.1 + f z.2 = z.1.1+z.2.1-(z.1.2+z.2.2) := by unfold f; abel
  simp_rw [he] at hs
  rw [← hμ,← hν,← hσ,← hτ,Measure.fst,Measure.fst,Measure.snd,Measure.snd,
    ← sum_pair _ _ measurable_fst measurable_fst,← sum_pair _ _ measurable_snd measurable_snd]
  exact SqBound.rms (by fun_prop) (by fun_prop) hs (by positivity) (by nlinarith)

theorem map (h : RMS μ ν a) {T : V d → V d} (hm : Measurable T) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x y, ‖T x - T y‖ ≤ L*‖x-y‖) : RMS (μ.map T) (ν.map T) (L*a) := by
  obtain ⟨ha,ρ,⟨hp,hμ,hν⟩,hi,hu⟩ := h
  have hx : SqBound ρ (fun z => T z.1 - T z.2) ((L*a)^2) := by
    apply SqBound.dominate (by fun_prop) (hi.const_mul (L^2))
    · filter_upwards with z
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb z.1 z.2) 2
    · rw [integral_const_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  rw [← hμ,← hν,Measure.fst,Measure.snd,Measure.map_map hm measurable_fst,
    Measure.map_map hm measurable_snd]
  exact SqBound.rms (hm.comp measurable_fst) (hm.comp measurable_snd) hx (by positivity) le_rfl

end Support.RMS
end Whittle
