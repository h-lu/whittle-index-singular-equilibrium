/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianRange
public import Mathlib.MeasureTheory.Integral.Pi

/-! # A common lower bound for translated standard Gaussian densities on a ball -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Gaussian
variable {I : Type*} [Fintype I]

def density (x : I → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)

theorem density_pos (x : I → ℝ) : 0 < density x :=
  prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

theorem density_cont : Continuous (density (I := I)) := by
  unfold density gaussianPDFReal
  fun_prop

theorem density_eq : Measure.pi (fun _ : I => gaussianReal 0 1) =
    volume.withDensity (fun x => ENNReal.ofReal (density x)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (density x)
    ∂(Measure.pi (fun _ : I => (volume : Measure ℝ))).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : Integrable density (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun _ => (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (density_pos x).le)]
  unfold density
  rw [integral_fintype_prod_eq_prod (fun _ : I => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp only [gaussianReal_apply_eq_integral _ one_ne_zero]

theorem lower {R : ℝ} (hr : 0 ≤ R) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      c • volume.restrict (Metric.closedBall (0 : I → ℝ) R) ≤
        Measure.pi (fun _ : I => gaussianReal 0 1) := by
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : I → ℝ) R).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self hr⟩ density_cont.continuousOn
  refine ⟨ENNReal.ofReal (density x),ENNReal.ofReal_pos.mpr (density_pos x),
    ENNReal.ofReal_ne_top,?_⟩
  rw [density_eq,← withDensity_const]
  apply le_trans _ (Measure.restrict_le_self (s := Metric.closedBall 0 R))
  rw [restrict_withDensity measurableSet_closedBall]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  exact ENNReal.ofReal_le_ofReal (hx hy)

theorem translated (r : ℝ) (hr : 0 < r) {R : ℝ} (hR : 0 ≤ R) :
    ∃ σ : Measure (I → ℝ), IsFiniteMeasure σ ∧ 0 < σ Set.univ ∧
      (∀ᵐ x ∂σ, ‖x‖ ≤ r) ∧ ∀ v : I → ℝ, ‖v‖ ≤ R →
        σ.map (v + ·) ≤ Measure.pi (fun _ => gaussianReal 0 1) := by
  obtain ⟨c,hc,hf,hm⟩ := lower (I := I) (add_nonneg hR hr.le)
  let s := Metric.closedBall (0 : I → ℝ) r
  have hs : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  refine ⟨c • volume.restrict s,⟨?_⟩,?_,?_,?_⟩
  · rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hf.lt_top (measure_lt_top _ _)
  · rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.mul_pos hc.ne' ((Metric.isOpen_ball.measure_pos volume ⟨(0 : I → ℝ),Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
  · refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact mem_closedBall_zero_iff.mp hx
  · intro v hv
    have hsub : s ⊆ (v + ·) ⁻¹' Metric.closedBall 0 (R+r) := fun x hx =>
      mem_closedBall_zero_iff.mpr ((norm_add_le v x).trans
        (add_le_add hv (mem_closedBall_zero_iff.mp hx)))
    have ht : Measurable (v + ·) := measurable_const.add measurable_id
    have he := Measure.map_mono (Measure.restrict_mono_set volume hsub) ht
    have hn : (volume : Measure (I → ℝ)).map (v + ·) = volume :=
      Measure.IsAddLeftInvariant.map_add_left_eq_self v
    rw [← Measure.restrict_map ht measurableSet_closedBall,hn] at he
    rw [Measure.map_smul c ht.aemeasurable]
    apply le_trans _ hm
    intro b
    exact mul_le_mul_right (he b) c

end Gaussian
end Whittle
