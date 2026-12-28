/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EscapeTest

/-! # Every balanced occupation pays strictly positive endpoint slack -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {K β ν : ℝ} {ρ : Measure (V d × V d)}

theorem Cut.cost_pos_or_zero (C : Cut d) (hS : D.Standard) (ν : ℝ) {x u : V d}
    (hu : u ∈ C.actions β x) : 0 ≤ dot (C.cost D ν) u := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Arm.slack_nonneg hS.1 hS.2.1 ν i _) (hu.1 i)

namespace Support.Balanced
variable (H : Balanced C D β ρ)
include H

theorem first : Integrable (fun z => z.1) ρ :=
  H.2.1.mono' measurable_fst.aestronglyMeasurable
    (ae_of_all _ fun z => le_add_of_nonneg_right (norm_nonneg z.2))

theorem second : Integrable (fun z => z.2) ρ :=
  H.2.1.mono' measurable_snd.aestronglyMeasurable
    (ae_of_all _ fun z => le_add_of_nonneg_left (norm_nonneg z.1))

theorem drift_int : Integrable (fun z => C.drift D z.1 z.2) ρ :=
  ((C.A D).toContinuousLinearMap.integrable_comp H.first).add
    ((C.B D).toContinuousLinearMap.integrable_comp H.second)

theorem dot_int (w : V d) : Integrable (fun z => dot w z.2) ρ := by
  simp only [dot_inner]
  exact H.second.const_inner _

theorem test {g : V d → ℝ} (hg : ValueLip g K) :
    (∫ z, C.smooth D g (C.drift D z.1 z.2) ∂ρ) = ∫ z, g z.1 ∂ρ := by
  have := H.1
  have he : (ρ.prod (C.noise D)).map (C.successor D) = ρ.fst := H.2.2.2
  have hi : Integrable g ρ.fst :=
    (integrable_map_measure hg.cont.aestronglyMeasurable measurable_fst.aemeasurable).mpr
      (hg.comp_int measurable_fst H.first.norm)
  rw [← he,integrable_map_measure hg.cont.aestronglyMeasurable
    (C.successor_cont D).measurable.aemeasurable] at hi
  change _ = ∫ z, g (Prod.fst z) ∂ρ
  rw [← integral_map measurable_fst.aemeasurable hg.cont.aestronglyMeasurable]
  change _ = ∫ z, g z ∂ρ.fst
  rw [← he,integral_map (C.successor_cont D).measurable.aemeasurable hg.cont.aestronglyMeasurable]
  exact (integral_prod _ hi).symm

theorem endpoint (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) :
    0 < ∫ z, dot (C.cost D (C.endpoint D β)) z.2 ∂ρ := by
  have := H.1
  obtain ⟨w,a,Hw⟩ := hs.direction h hS β
  obtain ⟨g,K,hg,he⟩ := Hw.test h hS
  have hp : 0 ≤ᵐ[ρ] fun z => dot (C.cost D (C.endpoint D β)) z.2 :=
    H.2.2.1.mono fun _ hz => C.cost_pos_or_zero hS _ hz.2
  refine (integral_nonneg_of_ae hp).lt_of_ne (fun hz => ?_)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hp (H.dot_int _)).mp hz.symm
  have hl := hg.comp_int measurable_fst H.first.norm
  have hr := (hg.smooth C D).comp_int (C.drift_cont D).measurable H.drift_int.norm
  let f := fun z : V d × V d => C.smooth D g (C.drift D z.1 z.2)-g z.1
  have hf : ∀ᵐ z ∂ρ, 0 < f z :=
    (H.2.2.1.and h0).mono fun z ha => sub_pos.mpr (he _ ha.1.1 _ ha.1.2 ha.2)
  have hi : (∫ z, f z ∂ρ) = 0 := by
    unfold f
    rw [integral_sub hr hl,H.test hg,sub_self]
  have hj := (integral_eq_zero_iff_of_nonneg_ae (f := f) (hf.mono fun _ hv => hv.le)
    (hr.sub hl)).mp hi
  obtain ⟨z,hs₁,hs₂⟩ := (hf.and hj).exists
  exact hs₁.ne' hs₂

end Support.Balanced

theorem Proofs.endpoint : EndpointObstructionGoal := by
  intro d D C ν hS h hs
  obtain ⟨w,hw⟩ := C.representation hS
  obtain ⟨hi,hp⟩ := hw.second h hS
  exact ⟨hi,hp,fun β => ⟨hs.free_sign h hS β,fun _ H => H.endpoint h hS hs⟩⟩

end Whittle
