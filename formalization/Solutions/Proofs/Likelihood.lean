/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianDensity

/-! # Second moment of the likelihood ratio for a translated Gaussian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
namespace Gaussian
variable {I : Type*} [Fintype I]

abbrev γ (I : Type*) [Fintype I] := Measure.pi (fun _ : I => gaussianReal 0 1)

def ratio (u x : I → ℝ) := exp (∑ i, (x i * u i - (u i)^2/2))

theorem ratio_cont (u : I → ℝ) : Continuous (ratio u) := by unfold ratio; fun_prop

theorem density_ratio (u x : I → ℝ) :
    density x * ratio u x = density (x - u) := by
  rw [density,ratio,Real.exp_sum,← Finset.prod_mul_distrib,density]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,Pi.sub_apply,
    mul_assoc,← Real.exp_add]
  ring_nf

theorem ratio_sq (u x : I → ℝ) :
    (ratio u x)^2 = exp (∑ i, (u i)^2) * ratio (u + u) x := by
  rw [ratio,ratio,sq,← Real.exp_add,← Real.exp_add,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem γ_integration (f : (I → ℝ) → ℝ) :
    (∫ x, f x ∂γ I) = ∫ x, density x * f x := by
  rw [γ,density_eq,integral_withDensity_eq_integral_toReal_smul
    density_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (density_pos x).le,smul_eq_mul])

theorem ratio_integration (u : I → ℝ) (f : (I → ℝ) → ℝ) :
    (∫ x, ratio u x * f x ∂γ I) = ∫ x, f (u+x) ∂γ I := by
  rw [γ_integration,γ_integration,← integral_add_left_eq_self
    (fun x => density x * (ratio u x * f x)) u]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [← mul_assoc,density_ratio,add_sub_cancel_left])

theorem ratio_mean (u : I → ℝ) :
    (∫ x, ratio u x ∂γ I) = 1 := by
  simpa using ratio_integration u (fun _ => 1)

theorem ratio_int (u : I → ℝ) : Integrable (ratio u) (γ I) := by
  by_contra hn
  exact one_ne_zero ((ratio_mean u).symm.trans (integral_undef hn))

theorem ratio_sq_int (u : I → ℝ) : Integrable (fun x => (ratio u x)^2) (γ I) := by
  simp_rw [ratio_sq]
  exact (ratio_int _).const_mul _

theorem ratio_variance (u : I → ℝ) :
    Integrable (fun x => (ratio u x - 1)^2) (γ I) ∧
    (∫ x, (ratio u x - 1)^2 ∂γ I) = exp (∑ i, (u i)^2) - 1 := by
  simp_rw [show ∀ x, (ratio u x - 1)^2 = (ratio u x)^2 - 2 * ratio u x + 1 from
    fun x => by ring]
  have hi : Integrable (fun x => (ratio u x)^2 - 2 * ratio u x) (γ I) :=
    (ratio_sq_int u).sub ((ratio_int u).const_mul 2)
  refine ⟨hi.add (integrable_const _),?_⟩
  rw [integral_add hi (integrable_const _),integral_sub (ratio_sq_int u)
    ((ratio_int u).const_mul _),integral_const_mul,ratio_mean,integral_const]
  simp_rw [ratio_sq]
  rw [integral_const_mul,ratio_mean,probReal_univ,one_smul]
  ring

end Gaussian
end Whittle
