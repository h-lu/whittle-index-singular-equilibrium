/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighCovariance

/-! # The stationary coordinate law splits and its first marginal obeys the scalar recursion -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

instance normal_prob : IsProbabilityMeasure normal := by unfold normal; infer_instance

theorem total_variance : rowNoise ∗ highNoise = fullNoise := by
  rw [rowNoise,highNoise,fullNoise,gaussianReal_conv_gaussianReal,add_zero]
  congr 1
  ext
  norm_num

theorem scaled_normal : normal.map (fun z => sigma*z) = fullNoise := by
  rw [normal,gaussianReal_map_const_mul,mul_zero,mul_one,fullNoise]
  congr 1
  ext
  change (Real.sqrt (cut.q*(1-cut.q)))^2 = _
  rw [Real.sq_sqrt (by norm_num [cut])]
  norm_num [cut]

theorem move_cont (β : ℝ) : Continuous (move β) := by unfold move; fun_prop

def highNext (β : ℝ) (p : (ℝ × ℝ) × ℝ) := move β p.1.1 + (p.1.2+p.2)

theorem highNext_meas (β : ℝ) : Measurable (highNext β) :=
  ((move_cont β).measurable.comp (measurable_fst.comp measurable_fst)).add
    ((measurable_snd.comp measurable_fst).add measurable_snd)

def coordLaw (β : ℝ) := (cut.mu arm β).map coord

instance coordLaw_prob (β : ℝ) : IsProbabilityMeasure (coordLaw β) := by
  have := (singular.stationary standard uniform β).1
  exact ⟨by rw [coordLaw,Measure.map_apply coord_cont.measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem separate_step (β : ℝ) : coordLaw β =
    (((coordLaw β).prod highNoise).map (highNext β)).prod rowNoise := by
  have hi := singular.stationary standard uniform β
  have := hi.1
  let f := (Prod.map (highNext β) (id : ℝ → ℝ)) ∘ MeasurableEquiv.prodAssoc.symm
  have hf : Measurable f :=
    ((highNext_meas β).prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable
  have he : coordLaw β = ((coordLaw β).prod (highNoise.prod rowNoise)).map f := by
    rw [coordLaw,← coord_law,Measure.map_prod_map _ _ coord_cont.measurable coord_cont.measurable,
      Measure.map_map hf (coord_cont.measurable.prodMap coord_cont.measurable)]
    conv_lhs => rw [← hi.2.2,Measure.map_map coord_cont.measurable (cut.step_cont arm β).measurable]
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi.2.1] with z hz
    change coord (cut.f arm β z.1 + z.2) =
      (move β (z.1 0)+(dot eta z.1+z.2 0),dot eta z.2)
    rw [coord_add,f_coord β hz]
    simp only [coord,Prod.mk_add_mk,zero_add,add_comm (dot eta _),add_assoc]
  refine he.trans ?_
  have hh := Measure.map_prod_map ((coordLaw β).prod highNoise) rowNoise
    (highNext_meas β) measurable_id
  rw [Measure.map_id] at hh
  rw [← Measure.prodAssoc_prod,Measure.map_map hf MeasurableEquiv.prodAssoc.measurable,hh]
  rfl

def highLaw (β : ℝ) := (coordLaw β).fst

instance highLaw_prob (β : ℝ) : IsProbabilityMeasure (highLaw β) := by
  unfold highLaw
  infer_instance

theorem highLaw_eq (β : ℝ) :
    highLaw β = ((coordLaw β).prod highNoise).map (highNext β) := by
  unfold highLaw
  conv_lhs => rw [separate_step β,Measure.fst_prod]

theorem split_law (β : ℝ) : coordLaw β = (highLaw β).prod rowNoise := by
  rw [highLaw_eq]
  exact separate_step β

theorem add_step (β : ℝ) : highLaw β =
    ((highLaw β).prod fullNoise).map (fun p => move β p.1+p.2) := by
  refine (highLaw_eq β).trans ?_
  rw [split_law,← total_variance,Measure.conv]
  have ha := Measure.map_prod_map (highLaw β) (rowNoise.prod highNoise)
    measurable_id (show Measurable (fun u : ℝ × ℝ => u.1+u.2) by fun_prop)
  rw [Measure.map_id] at ha
  have hf : Measurable (fun p : ℝ × ℝ => move β p.1+p.2) :=
    ((move_cont β).measurable.comp measurable_fst).add measurable_snd
  rw [ha,Measure.map_map hf (by fun_prop),← Measure.prodAssoc_prod,
    Measure.map_map (hf.comp (by fun_prop)) MeasurableEquiv.prodAssoc.measurable]
  rfl

theorem high_invariant (β : ℝ) : invariant β (highLaw β) := by
  refine ⟨inferInstance,Eq.trans ?_ (add_step β).symm⟩
  have ha := Measure.map_prod_map (highLaw β) normal measurable_id
    (show Measurable (fun z : ℝ => sigma*z) by fun_prop)
  rw [Measure.map_id,scaled_normal] at ha
  have hf : Measurable (fun p : ℝ × ℝ => move β p.1+p.2) :=
    ((move_cont β).measurable.comp measurable_fst).add measurable_snd
  rw [ha,Measure.map_map hf (by fun_prop)]
  rfl

end Variance
end Whittle
