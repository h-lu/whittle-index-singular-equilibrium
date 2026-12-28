/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EqualCorrection

/-! # The exact equality criterion on the whole tangent space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ}

theorem priority_criterion (H : BranchData C D ν .optimum) (hu : D.Uniform C.q C.p)
    (he : C.JW D ν β = C.JOpt D ν β) :
    C.SW D ν β = C.SOpt D ν β ↔ C.LinearSelects D ν β (C.w β) := by
  have ht := H.opt_pair (H.priority_occupation hu he)
  have hw := H.priority_selects hu he
  have hμ := H.2.1.stationary H.1 hu β
  let g := fun x => C.linearGap D ν β .optimum x (C.w β x)
  have hi : Integrable g (C.mu D β) := by
    have hj := ht.gap_integral H
    exact (integrable_map_measure hj.aestronglyMeasurable
      (measurable_id.prodMk hw.1).aemeasurable).mp hj
  have hp : 0 ≤ᵐ[C.mu D β] g := by
    filter_upwards [hμ.2.1] with x hx
    apply H.linearGap_nonneg
    rw [C.w_proj D hx]
    exact hw.2 _ (C.proj_tangent D x)
  have hc : Continuous g := by
    have hh' : Continuous (fun x : V d => (β,x)) := continuous_const.prodMk continuous_id
    have hm := C.w_cont.comp hh'
    simp only [Function.comp_def] at hm
    have ha : Continuous (fun x => (β,x,C.w β x)) :=
      continuous_const.prodMk (continuous_id.prodMk hm)
    have hb : Continuous (fun x : V d => (β,x)) := continuous_const.prodMk continuous_id
    have hh := (H.d0_rows.joint.comp ha).sub (H.min_cont.comp hb)
    simp only [Function.comp_def] at hh
    exact hh
  have hf : C.Factors D g := by
    intro x hx
    unfold g Cut.linearGap
    rw [Cut.proj_proj,C.w_proj D hx]
  rw [H.priority_difference hu he,add_eq_left,integral_eq_zero_iff_of_nonneg_ae hp hi]
  constructor
  · intro hz
    have hh := H.2.1.zero_projected H.1.1 H.2.2.1 hμ hc hf hz
    exact ⟨hw,fun x hx => ⟨(C.w_proj D hx β).symm,(H.linearGap_zero _ _ _).mp (hh x hx)⟩⟩
  intro hs
  exact hμ.2.1.mono fun x hx => (H.linearGap_zero _ _ _).mpr (hs.2 x hx).2

end Support.BranchData

theorem Proofs.equality : EqualityGoal := by
  intro d D C ν H hu β he
  exact ⟨H.equal_bias hu he,H.priority_criterion hu he,
    fun ha _ hx => H.endpoint_unique hu he ha hx⟩

end Whittle
