/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NormalTail

/-! # Fubini identities for centered tests of a common normal variable -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Quantile
open Set
variable {f v : ℝ → ℝ}

def tail (f : ℝ → ℝ) (t : ℝ) := ∫ x in Ici t, f x ∂normal
def ramp (v : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, v t ∂normal

theorem ramp_pair (hf : Integrable f normal) (hv : Integrable v normal) :
    Integrable (fun x => f x * ramp v x) normal ∧
    Integrable (fun t => tail f t * v t) normal ∧
    (∫ x, f x * ramp v x ∂normal) = ∫ t, tail f t * v t ∂normal := by
  let F (x t : ℝ) := if t ≤ x then f x * v t else 0
  have hi : Integrable (Function.uncurry F) (normal.prod normal) :=
    (hf.mul_prod hv).indicator (show MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1}
      from measurableSet_le measurable_snd measurable_fst)
  have ha (x) : (∫ t, F x t ∂normal) = f x * ramp v x := by
    rw [ramp,← integral_const_mul,← integral_indicator measurableSet_Iic]
    rfl
  have hb (t) : (∫ x, F x t ∂normal) = tail f t * v t := by
    rw [tail,← integral_mul_const,← integral_indicator measurableSet_Ici]
    rfl
  simp_rw [← ha,← hb]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,integral_integral_swap hi⟩

theorem paired (hf : Integrable f normal) (hf0 : ∫ x, f x ∂normal = 0)
    (hv : Integrable v normal) (c : ℝ) :
    Integrable (fun x => f x * (ramp v x - c)) normal ∧
    Integrable (fun t => tail f t * v t) normal ∧
    (∫ x, f x * (ramp v x - c) ∂normal) = ∫ t, tail f t * v t ∂normal := by
  obtain ⟨hi,hj,he⟩ := ramp_pair hf hv
  simp_rw [mul_sub]
  refine ⟨hi.sub (hf.mul_const _),hj,?_⟩
  rw [integral_sub hi (hf.mul_const _),integral_mul_const,hf0,zero_mul,sub_zero,he]

def strip (x t : ℝ) : ℝ := (if t ≤ x then 1 else 0) - (if t ≤ 0 then 1 else 0)

theorem strip_meas : Measurable (Function.uncurry strip) := by
  unfold Function.uncurry strip
  exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_snd measurable_const)
        measurable_const measurable_const)

theorem strip_integral (x a : ℝ) :
    Integrable (fun t => a * strip x t) ∧
    (∫ t, a * strip x t) = a*x ∧ (∫ t, ‖a * strip x t‖) = ‖a*x‖ := by
  rcases le_total 0 x with hx|hx
  · have he (t) : a * strip x t = (Ioc 0 x).indicator (fun _ => a) t := by
      simp only [strip,indicator,mem_Ioc]
      split_ifs <;> first | ring1 | grind
    simp_rw [he,norm_indicator_eq_indicator_norm]
    refine ⟨(integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc,?_⟩
    rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
    simp [Real.volume_real_Ioc,hx,mul_comm,abs_of_nonneg hx]
  · have he (t) : a * strip x t = (Ioc x 0).indicator (fun _ => -a) t := by
      simp only [strip,indicator,mem_Ioc]
      split_ifs <;> first | ring1 | grind
    simp_rw [he,norm_indicator_eq_indicator_norm]
    refine ⟨(integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc,?_⟩
    rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
    simp [Real.volume_real_Ioc,hx,mul_comm,abs_of_nonpos hx]

theorem tail_vol (hf : Integrable f normal) (hf0 : ∫ x, f x ∂normal = 0)
    (hx : Integrable (fun x => f x * x) normal) :
    Integrable (tail f) ∧ (∫ x, f x * x ∂normal) = ∫ t, tail f t := by
  let G (x t : ℝ) := f x * strip x t
  have hi : Integrable (Function.uncurry G) (normal.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry G) (normal.prod volume) :=
      hf.aestronglyMeasurable.comp_fst.mul strip_meas.aestronglyMeasurable
    apply (integrable_prod_iff hm).mpr
    refine ⟨ae_of_all _ fun x => (strip_integral x (f x)).1,?_⟩
    exact hx.norm.congr (ae_of_all _ fun x => (strip_integral x (f x)).2.2.symm)
  have he (t) : (∫ x, G x t ∂normal) = tail f t := by
    have hb (x) : G x t = (Ici t).indicator f x - f x * (if t ≤ 0 then 1 else 0) := by
      simp [G,strip,indicator,mul_sub]
    simp_rw [hb]
    rw [integral_sub (hf.indicator measurableSet_Ici) (hf.mul_const _),
      integral_indicator measurableSet_Ici,integral_mul_const,hf0,zero_mul,sub_zero]
    rfl
  have ha : tail f = fun t => ∫ x, G x t ∂normal := funext fun t => (he t).symm
  rw [ha]
  exact ⟨hi.integral_prod_right,(integral_congr_ae (ae_of_all _ fun x =>
    (strip_integral x (f x)).2.1.symm)).trans (integral_integral_swap hi)⟩

theorem tail_pair (hf : Integrable f normal) (hf0 : ∫ x, f x ∂normal = 0)
    (hx : Integrable (fun x => f x * x) normal) :
    Integrable (fun t => tail f t / φ t) normal ∧
    (∫ x, f x * x ∂normal) = ∫ t, tail f t / φ t ∂normal := by
  have he (t) : φ t * (tail f t / φ t) = tail f t := by field_simp [(φ_pos t).ne']
  rw [φ_int,φ_integral (fun t => tail f t / φ t)]
  simp_rw [he]
  exact tail_vol hf hf0 hx

end Quantile
end Whittle
