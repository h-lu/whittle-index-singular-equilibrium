/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ControlBalance
public import Solutions.Proofs.EndpointObstruction

/-! # Attaining the average Bellman cost under a balanced Gaussian occupation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x : V d} {ρ : ControlLaw d}
    {μ : Measure (V d × V d)} {g L : V d → ℝ} {ν β K J M r : ℝ}

theorem StableControl.pair_bound (H : C.StableControl D ν β J g L M r)
    (hD : D.Stochastic) (hi : C.Moments D β x ρ) (hm : C.Minimizing D ν J g ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, Integrable (fun z => ‖z‖) (pairLaw ρ i) ∧
      ∫ z, ‖z‖ ∂pairLaw ρ i ≤ B := by
  have := hi.law.1
  obtain ⟨S,hS,ht⟩ := H.bounded_states hD hi hm
  have hp := H.pos
  refine ⟨S + M*(1+S),by positivity,?_⟩
  intro i
  have hx := (hi.states i).norm
  have hf : Integrable (fun ω => ‖ω i‖) ρ := ((hi.states i).prodMk (hi.actions i)).norm
  have he := (measurable_pi_apply (X := fun _ : ℕ => V d × V d) i).aemeasurable (μ := ρ)
  rw [pairLaw,integrable_map_measure continuous_norm.aestronglyMeasurable he,
    integral_map he continuous_norm.aestronglyMeasurable]
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∫ ω, ‖(ω i).1‖ + M*(1+‖(ω i).1‖) ∂ρ := by
      apply integral_mono_ae hf (hx.add (((integrable_const _).add hx).const_mul _))
      filter_upwards [(hi.law.2.2 i).1,hm i] with ω hw hω
      have hb := (H.step _ hw.1 _ hw.2 0 le_rfl (by rw [hω,add_zero])).2
      rw [add_zero] at hb
      change ‖ω i‖ ≤ ‖(ω i).1‖ + M*(1+‖(ω i).1‖)
      rw [Prod.norm_def]
      refine max_le (le_add_of_nonneg_right (by positivity))
        (((norm_le_l1 _).trans hb).trans (le_add_of_nonneg_left (norm_nonneg _)))
    _ ≤ _ := by
      have hy : Integrable (fun ω => M*(1+‖(ω i).1‖)) ρ := ((integrable_const _).add hx).const_mul _
      rw [integral_add hx hy,integral_const_mul,
        integral_add (integrable_const _) hx,integral_const,probReal_univ,one_smul]
      exact add_le_add (ht i) (mul_le_mul_of_nonneg_left (add_le_add_right (ht i) _) hp.le)

theorem Candidate.occupation (H : C.Candidate D ν β K J g) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) :
    ∃ μ, Support.Balanced C D β μ ∧ ∀ᵐ z ∂μ, C.bell D ν 1 g z.1 z.2 = J + g z.1 := by
  obtain ⟨ρ,ha,hm⟩ := H.attain h hS (tangent d).zero_mem
  have := ha.1
  obtain ⟨L,M,r,hd⟩ := H.stable hS hs
  obtain ⟨B,hB,hb⟩ := hd.pair_bound hS.1 (hd.moments ha hm) hm
  obtain ⟨φ,μ,hφ,hw,hi,_⟩ := meanLaw_compact (fun _ => inferInstance) hB hb
  let s := {z : V d × V d | z.1 ∈ tangent d ∧ z.2 ∈ C.actions β z.1 ∧
      C.bell D ν 1 g z.1 z.2 = J + g z.1}
  have hc : IsClosed s := ((tangent d).isClosed_of_finiteDimensional.preimage continuous_fst).inter
    ((C.closed_actions β).inter (isClosed_eq (C.bell_cont D ν 1 H.normal.lip)
      (continuous_const.add (H.normal.lip.cont.comp continuous_fst))))
  have ht (i) : ∀ᵐ z ∂pairLaw ρ i, z ∈ s := by
    apply (ae_map_iff (p := fun z : V d × V d => z ∈ s)
      (measurable_pi_apply (X := fun _ : ℕ => V d × V d) i).aemeasurable hc.measurableSet).mpr
    exact ((ha.2.2 i).1.and (hm i)).mono fun _ hp => ⟨hp.1.1,hp.1.2,hp.2⟩
  have he := hw.closed hc (fun _ => meanLaw_ae ht _)
  exact ⟨μ,⟨hw.1,(hi.mono' measurable_fst.aestronglyMeasurable
    (ae_of_all _ norm_fst_le)).norm.add (hi.mono' measurable_snd.aestronglyMeasurable
      (ae_of_all _ norm_snd_le)).norm,he.mono fun _ ht => ⟨ht.1,ht.2.1⟩,
    ha.balance hφ hw⟩,he.mono fun _ ht => ht.2.2⟩

end Cut
end Whittle
