/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Transitions

/-! # Translated laws and mixtures used in the common transition component -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ}

def shiftLaw (η : Measure (V d)) (v : V d) := η.map (v + ·)

@[simp] theorem shiftLaw_zero (η : Measure (V d)) : shiftLaw η 0 = η := by
  rw [shiftLaw,show (fun x : V d => 0+x) = id from funext zero_add,Measure.map_id]

def mixLaw (T : V d →ₗ[ℝ] V d) (σ η : Measure (V d)) :=
  (σ.prod η).map (fun a => T a.1 + a.2)

instance mix_finite (T : V d →ₗ[ℝ] V d) (σ η : Measure (V d)) [IsFiniteMeasure σ]
    [IsFiniteMeasure η] : IsFiniteMeasure (mixLaw T σ η) := by
  unfold mixLaw
  infer_instance

theorem mix_pos (T : V d →ₗ[ℝ] V d) {σ η : Measure (V d)} [SFinite η]
    (hσ : 0 < σ Set.univ) (hη : 0 < η Set.univ) :
    0 < mixLaw T σ η Set.univ := by
  have hm : Measurable (fun a : V d × V d => T a.1 + a.2) :=
    (T.continuous_of_finiteDimensional.measurable.comp measurable_fst).add measurable_snd
  rw [mixLaw,Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,
    ← Set.univ_prod_univ,Measure.prod_prod]
  exact ENNReal.mul_pos hσ.ne' hη.ne'

theorem shift_mix (T : V d →ₗ[ℝ] V d) (σ η : Measure (V d)) [SFinite η]
    (v : V d) {s : Set (V d)} (hs : MeasurableSet s) :
    shiftLaw (mixLaw T σ η) v s = ∫⁻ q, shiftLaw η (v + T q) s ∂σ := by
  have hm : Measurable (fun a : V d × V d => T a.1 + a.2) :=
    (T.continuous_of_finiteDimensional.measurable.comp measurable_fst).add measurable_snd
  have hv (v : V d) : Measurable (v + ·) := measurable_const.add measurable_id
  rw [shiftLaw,mixLaw,Measure.map_map (hv v) hm,
    Measure.map_apply ((hv v).comp hm) hs,Measure.prod_apply (hs.preimage ((hv v).comp hm))]
  apply lintegral_congr
  intro x
  rw [shiftLaw,Measure.map_apply (hv _) hs,Set.preimage_preimage]
  simp only [Function.comp_def,add_assoc]

end Whittle
