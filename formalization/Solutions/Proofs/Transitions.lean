/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianPath

/-! # Iterated transition probabilities and lower bounds for one initial step -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} (C : Cut d) (D : Arm d) (β : ℝ)

def forward (g : V d → ℝ≥0∞) (x : V d) :=
  ∫⁻ z, g (C.f D β x + z) ∂C.noise D

def trans (n : ℕ) (x : V d) := (evolveW C D β)^[n] (Measure.dirac x)

instance trans_prob (n : ℕ) (x : V d) : IsProbabilityMeasure (C.trans D β n x) := by
  unfold trans
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac x))
  | succ n ih => rw [Function.iterate_succ_apply']; infer_instance

theorem forward_meas {g : V d → ℝ≥0∞} (hg : Measurable g) :
    Measurable (C.forward D β g) :=
  Measurable.lintegral_prod_right' (hg.comp (C.step_cont D β).measurable)

theorem forward_iter_meas (n : ℕ) {g : V d → ℝ≥0∞} (hg : Measurable g) :
    Measurable ((C.forward D β)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact C.forward_meas D β ih

theorem evolve_test (μ : Measure (V d)) {g : V d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂evolveW C D β μ = ∫⁻ x, C.forward D β g x ∂μ := by
  have hm := (C.step_cont D β).measurable
  rw [evolveW,lintegral_map hg hm]
  exact lintegral_prod _ (hg.comp hm).aemeasurable

theorem evolve_iter_test (μ : Measure (V d)) (n : ℕ) {g : V d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(evolveW C D β)^[n] μ = ∫⁻ x, (C.forward D β)^[n] g x ∂μ := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',C.evolve_test D β _ hg,ih (C.forward_meas D β hg),
      Function.iterate_succ_apply]

theorem trans_apply (n : ℕ) (x : V d) {s : Set (V d)} (hs : MeasurableSet s) :
    C.trans D β n x s = (C.forward D β)^[n] (s.indicator 1) x := by
  rw [trans,← lintegral_indicator_one hs,
    C.evolve_iter_test D β _ n (measurable_one.indicator hs),lintegral_dirac]

theorem evolve_iter (μ : Measure (V d)) (n : ℕ) {s : Set (V d)} (hs : MeasurableSet s) :
    (evolveW C D β)^[n] μ s = ∫⁻ x, C.trans D β n x s ∂μ := by
  simp_rw [C.trans_apply D β n _ hs]
  rw [← lintegral_indicator_one hs,C.evolve_iter_test D β _ n (measurable_one.indicator hs)]

theorem trans_meas (n : ℕ) {s : Set (V d)} (hs : MeasurableSet s) :
    Measurable (fun x => C.trans D β n x s) := by
  simp_rw [C.trans_apply D β n _ hs]
  exact C.forward_iter_meas D β n (measurable_one.indicator hs)

theorem trans_succ (n : ℕ) (x : V d) {s : Set (V d)} (hs : MeasurableSet s) :
    C.trans D β (n+1) x s = ∫⁻ z, C.trans D β n (C.f D β x + z) s ∂C.noise D := by
  simp_rw [C.trans_apply D β _ _ hs,Function.iterate_succ_apply']
  rfl

theorem trans_minor (n : ℕ) (x : V d) {s : Set (V d)} (hs : MeasurableSet s)
    {σ : Measure (V d)} {z : V d} (hσ : σ.map (z + ·) ≤ C.noise D) :
    (∫⁻ q, C.trans D β n (C.f D β x + (z+q)) s ∂σ) ≤ C.trans D β (n+1) x s := by
  rw [C.trans_succ D β n x hs]
  have hg : Measurable (fun y => C.trans D β n (C.f D β x + y) s) :=
    (C.trans_meas D β n hs).comp (measurable_const.add measurable_id)
  have hz : Measurable (z + ·) := measurable_const.add measurable_id
  rw [← lintegral_map hg hz]
  exact lintegral_mono' hσ le_rfl

end Cut
end Whittle
