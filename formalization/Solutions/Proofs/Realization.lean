/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Frequency

/-! # Independent products of the realizing single-arm trajectory laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support

theorem Proofs.relaxedRealization : RelaxedRealizationGoal := by
  intro d D hD hR α z hz
  obtain ⟨σ,hσ⟩ := Arm.feasible_implements hz
  have h (x : State d) := (Arm.one_law hD (fun _ => σ) x).exists
  choose μ hp using h
  have ht := fun x => Arm.sample_frequency hD hR hz hσ (hp x)
  refine ⟨Arm.feasible_pos hD hR hz,σ,hσ,fun x => ⟨μ x,hp x,ht x⟩,?_⟩
  intro N x hN
  let P := fun l : Fin N => μ (x l)
  let _ : ∀ l, IsProbabilityMeasure (P l) := fun l => (hp (x l)).1
  let ρ := Measure.pi P
  have he (l : Fin N) : ρ.map (fun ω => ω l) = P l := (measurePreserving_eval P l).map_eq
  refine ⟨ρ,by unfold ρ; infer_instance,fun l => by rw [he]; exact hp _,?_,?_⟩
  · intro A hA
    have hs : {ω : Fin N → OnePath d | ∀ l, ω l ∈ A l} = Set.univ.pi A := by
      ext ω
      simp
    rw [hs,Measure.pi_pi]
    apply prod_congr rfl
    intro l _
    rw [← he l,Measure.map_apply (measurable_pi_apply l) (hA l)]
    rfl
  · have ha : ∀ᵐ ω ∂ρ, ∀ l i a, Tendsto (fun n => oneFrequency (ω l) n i a) atTop
        (𝓝 (z i a)) := by
      refine ae_all_iff.mpr fun l => ae_of_ae_map (μ := ρ)
        (f := fun ω : Fin N → OnePath d => ω l)
        (p := fun u => ∀ i a, Tendsto (fun n => oneFrequency u n i a) atTop (𝓝 (z i a)))
        (measurable_pi_apply l).aemeasurable ?_
      rw [he]
      exact ht _
    filter_upwards [ha] with ω hω
    intro i a
    have ht' := (tendsto_finsetSum univ fun l _ => hω l i a).div_const (N : ℝ)
    simpa [hN.ne'] using ht'

end Whittle
