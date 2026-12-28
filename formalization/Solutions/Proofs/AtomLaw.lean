/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProductChange
public import Whittle.Support.Sampling

/-! # Integrals and joint laws of finitely many weighted outcomes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {I J E F : Type*} [Fintype I] [Fintype J] [MeasurableSpace E] [MeasurableSpace F]

def atoms (w : I → ℝ) (f : I → E) :=
  Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (f i)

namespace atoms
variable {w : I → ℝ} {f : I → E}

theorem prob (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (f : I → E) :
    IsProbabilityMeasure (atoms w f) := by
  constructor
  simp only [atoms,Measure.sum_apply_of_countable,tsum_fintype,smul_apply,
    smul_eq_mul,measure_univ,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),ht,
    ENNReal.ofReal_one]

variable [MeasurableSingletonClass E] [MeasurableSingletonClass F]

theorem ae {P : E → Prop} (h : ∀ i, P (f i)) (w : I → ℝ) : ∀ᵐ x ∂atoms w f, P x := by
  rw [ae_iff,atoms,Measure.sum_apply_of_countable]
  exact tsum_eq_zero_iff.mpr fun i => by
    rw [smul_apply,Measure.dirac_apply,Set.indicator_of_notMem (show f i ∉ {x | ¬P x} from not_not.mpr (h i)),
      smul_zero]

theorem integrable {G : Type*} [NormedAddCommGroup G] (w : I → ℝ) (f : I → E) (g : E → G) :
    Integrable g (atoms w f) := by
  rw [atoms,Measure.sum_fintype,integrable_finsetSum_measure]
  exact fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hw : ∀ i, 0 ≤ w i) (f : I → E) (g : E → G) :
    ∫ x, g x ∂atoms w f = ∑ i, w i • g (f i) := by
  rw [atoms,Measure.sum_fintype,integral_finsetSum_measure]
  · exact sum_congr rfl fun i _ => by rw [integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (hw i)]
  · exact fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem event (hw : ∀ i, 0 ≤ w i) (f : I → E) (s : Set E) (hs : MeasurableSet s) :
    (atoms w f).real s = ∑ i, w i * indR (f i ∈ s) := by
  rw [← integral_indicator_one hs, integral hw]
  exact sum_congr rfl fun i _ => by by_cases hi : f i ∈ s <;> simp [hi]

omit [Fintype I] in
theorem map (w : I → ℝ) (f : I → E) {g : E → F} (hg : Measurable g) :
    (atoms w f).map g = atoms w (g ∘ f) := by
  rw [atoms,Measure.map_sum hg.aemeasurable]
  simp only [Measure.map_smul _ hg.aemeasurable,Measure.map_dirac,atoms,Function.comp_apply]

omit [MeasurableSingletonClass E] in
theorem equiv {v : J → ℝ} {g : J → E} (e : I ≃ J)
    (hw : ∀ i, w i = v (e i)) (hf : ∀ i, f i = g (e i)) :
    atoms w f = atoms v g := by
  simp only [atoms,Measure.sum_fintype]
  exact Fintype.sum_equiv e _ _ fun i => by rw [hw,hf]

end atoms

namespace Draw
variable [MeasurableSingletonClass E] [MeasurableSingletonClass F] [DecidableEq I]
    {p : I → J → ℝ}

theorem Rows.indep (hp : Rows p) (s : Finset I) (f : (I → J) → E) (g : (I → J) → F)
    (hf : ∀ x y, f (mix s x y) = f x) (hg : ∀ x y, g (mix s x y) = g y) :
    atoms (joint p) (fun x => (f x,g x)) = (atoms (joint p) f).prod (atoms (joint p) g) := by
  have := atoms.prob hp.pos hp.sum f
  have := atoms.prob hp.pos hp.sum g
  have := atoms.prob hp.pos hp.sum (fun x => (f x,g x))
  symm
  apply Measure.prod_eq
  intro u v hu hv
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul]
  rw [← measureReal_def,← measureReal_def,← measureReal_def,
    atoms.event hp.pos _ _ (hu.prod hv),atoms.event hp.pos _ _ hu,atoms.event hp.pos _ _ hv,
    hp.mix_test s (fun x => indR ((f x,g x) ∈ u ×ˢ v)),sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_assoc]
  apply congrArg (joint p x * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : f x ∈ u <;> simp [hf,hg,h]

end Draw
end Whittle
