/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryPair

/-! # Stationary cancellation and the nonnegative cost of a nonminimal row -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {ρ : Measure (V d × V d)}

namespace Cut.StationaryPair
variable (h : C.StationaryPair D ν β i ρ)
include h

theorem powers (k : ℕ) : Integrable (fun z => (1+‖z.1‖)^k) ρ := by
  obtain ⟨_,_,hc,ht⟩ := h.tail
  have hc' : Continuous (fun x : V d => (1+‖x‖)^k) := by fun_prop
  exact (integrable_map_measure hc'.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (ht.polynomial hc k).1

theorem project_mean {f : V d → ℝ} (hi : Integrable f (projectedLaw C D ν β i)) :
    Integrable (fun z => f (C.proj D z.1)) ρ ∧
    (∫ z, f (C.proj D z.1) ∂ρ) = ∫ y, f y ∂projectedLaw C D ν β i := by
  have hm := ((C.proj D).continuous.measurable.comp measurable_fst).aemeasurable (μ := ρ)
  have he : ρ.map (C.proj D ∘ Prod.fst) = projectedLaw C D ν β i := by
    rw [← Measure.map_map (C.proj D).continuous.measurable measurable_fst]
    exact h.projection
  rw [← he] at hi ⊢
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable hm).mp hi,
    (integral_map hm hi.aestronglyMeasurable).symm⟩

variable (H : BranchData C D ν i)
include H

theorem row_integrals :
    let f := C.rowBias D ν β i
    Integrable (fun z => f z.1) ρ ∧ Integrable (C.after D f) ρ ∧
      (∫ z, C.after D f z ∂ρ) = ∫ z, f z.1 ∂ρ := by
  obtain ⟨_,_,hc,ht⟩ := h.tail
  obtain ⟨A,_,ha⟩ := H.rowBias_bound (show 0 < |β|+1 by positivity)
  have hj : Continuous (C.rowBias D ν β i) :=
    by
      have ht' : Continuous (fun x : V d => (β,x)) := continuous_const.prodMk continuous_id
      have he := H.rowBias_cont.comp ht'
      simpa only [Function.comp_def] using he
  have hi := ((ht.polynomial hc (growth i)).1.const_mul A).mono' hj.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
      (ha _ (le_add_of_nonneg_right zero_le_one) x))
  exact ⟨(integrable_map_measure hj.aestronglyMeasurable measurable_fst.aemeasurable).mp hi,
    h.stationary_test hj hi⟩

theorem gap_integral : Integrable (fun z => C.linearGap D ν β i z.1 z.2) ρ := by
  have hv := h.project_mean (H.min_profile.stationary_int H β)
  unfold linearGap
  refine Integrable.sub ?_ hv.1
  have hm : Continuous (fun z : V d × V d => C.d0 D ν β i (C.proj D z.1) z.2) :=
    by
      have ht : Continuous (fun z : V d × V d => (β,z)) := continuous_const.prodMk continuous_id
      have he := H.d0_rows.joint.comp ht
      simpa only [Function.comp_def] using he
  have hR : 0 < |β|+1 := by positivity
  have hβ : |β| ≤ |β|+1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨A,hA,ha⟩ := H.d0_rows.growth hR
  obtain ⟨B,hB,hb⟩ := H.face_bound hR
  apply ((h.powers (rowDegree i+1)).const_mul (A*B)).mono' hm.aestronglyMeasurable
  filter_upwards [h.face] with z hz
  rw [Real.norm_eq_abs,pow_succ',← mul_assoc]
  refine (ha β hβ _ (C.proj_mem D z.1) _).trans ?_
  have hu := hb β hβ _ (C.proj_mem D z.1) _ hz.2
  rw [mul_assoc A B]
  have he := C.norm_proj D z.1
  gcongr
  exact hu.trans (by gcongr)

theorem cost_formula :
    Integrable (C.correctionCost D ν β i) ρ ∧
    (∫ z, C.correctionCost D ν β i z ∂ρ) =
      (∫ y, C.secondCost D ν β i y ∂projectedLaw C D ν β i) +
      ∫ z, C.linearGap D ν β i z.1 z.2 ∂ρ := by
  obtain ⟨hi,hj,he⟩ := h.row_integrals H
  obtain ⟨hk,hh⟩ := h.project_mean (H.second_profile.stationary_int H β)
  have hl := h.gap_integral H
  have hm : C.correctionCost D ν β i =ᵐ[ρ] (fun z => C.rowBias D ν β i z.1 +
      C.secondCost D ν β i (C.proj D z.1) + C.linearGap D ν β i z.1 z.2 -
      C.after D (C.rowBias D ν β i) z) :=
    h.face.mono fun _ hz => eq_sub_of_add_eq (H.row_balance hz.1 hz.2)
  have hx : Integrable (fun z => C.rowBias D ν β i z.1 +
      C.secondCost D ν β i (C.proj D z.1)) ρ := hi.add hk
  have hy : Integrable (fun z => C.rowBias D ν β i z.1 +
      C.secondCost D ν β i (C.proj D z.1) + C.linearGap D ν β i z.1 z.2) ρ := hx.add hl
  refine ⟨(hy.sub hj).congr hm.symm,?_⟩
  rw [integral_congr_ae hm,integral_sub hy hj,integral_add hx hl,integral_add hi hk,hh,he]
  ring

end Cut.StationaryPair
end Whittle
