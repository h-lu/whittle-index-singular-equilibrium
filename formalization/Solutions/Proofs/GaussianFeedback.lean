/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DecisionPaths

/-! # Admissibility, randomized representation and measurable selectors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Decision
variable {d n : ℕ} {C : Cut d} {D : Arm d} {β : ℝ} {x : V d} {ρ : ControlLaw d}
    {κ : Feedback d} {σ : Selector d}

theorem Transitions.marginal [IsProbabilityMeasure ρ] (ht : Transitions C D ρ) (n : ℕ) :
    ρ.map (C.innovation D n) = C.noise D := by
  have he := congrArg Measure.snd (ht.noise n)
  rw [Measure.snd_map_prodMk (past_measurable n) (C.innovation_measurable D n),
    Measure.snd_prod] at he
  exact he

theorem Transitions.admissible [IsProbabilityMeasure ρ] (ht : Transitions C D ρ)
    (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d)
    (hz : ∀ᵐ ω ∂ρ, (ω 0).1 = x) (hκ : Allowed C β κ) (hd : Decisions κ ρ) :
    C.Admissible D β x ρ := by
  have ha (n : ℕ) : ∀ᵐ ω ∂ρ, (ω n).1 ∈ tangent d := by
    induction n with
    | zero => exact hz.mono fun _ he => he.symm ▸ hx
    | succ n ih =>
      have he := (h.centered hD).2.1
      rw [← ht.marginal n] at he
      filter_upwards [ih,ae_of_ae_map (C.innovation_measurable D n).aemeasurable he] with ω hw hv
      have hb := (tangent d).add_mem hv (C.drift_mem hD hw (ω n).2)
      rwa [Cut.innovation,sub_add_cancel] at hb
  refine ⟨inferInstance,hz,fun n => ⟨(ha n).and ?_,ht.noise n⟩⟩
  have hh : ∀ᵐ a ∂ρ.map (obs n), a.2 ∈ tangent d :=
    (ae_map_iff (obs_measurable n).aemeasurable
      (measurable_snd (tangent d).isClosed_of_finiteDimensional.measurableSet)).mpr (ha n)
  apply ae_of_ae_map (μ := ρ) (joint_measurable n).aemeasurable
    (p := fun a => a.2 ∈ C.actions β a.1.2)
  rw [hd n]
  exact Measure.ae_compProd_of_ae_ae (action_measurable measurable_fst.snd measurable_snd)
    (hh.mono fun a hm => (hκ n).2 a hm)

theorem unique_law (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d)
    (hκ : Allowed C β κ) :
    ∃! ρ, C.Admissible D β x ρ ∧ Uses κ ρ := by
  obtain ⟨ρ,hρ,hz,ht,hd⟩ := build C D hκ x
  have ha := ht.admissible h hD hx hz hκ hd
  have hu := (decisions_iff hκ).mp hd
  exact ⟨ρ,⟨ha,hu⟩,fun _ hy => unique hy.1 ha hκ hy.2 hu⟩

def deterministic (hσ : Measurable σ) : Feedback d :=
  fun _ => Kernel.deterministic (fun a => σ a.2) (hσ.comp measurable_snd)

theorem permitted (hσ : Measurable σ) (hf : ∀ y ∈ tangent d, σ y ∈ C.actions β y) :
    Allowed C β (deterministic hσ) := by
  intro n
  refine ⟨by unfold deterministic; infer_instance,?_⟩
  intro a ha
  unfold deterministic
  rw [Kernel.deterministic_apply,ae_dirac_eq]
  exact hf _ ha

theorem follows_iff [IsProbabilityMeasure ρ] (hσ : Measurable σ)
    (hf : ∀ y ∈ tangent d, σ y ∈ C.actions β y) :
    Cut.follows σ ρ ↔ Uses (deterministic hσ) ρ := by
  rw [← decisions_iff (permitted hσ hf)]
  unfold Decisions Cut.follows
  apply forall_congr'
  intro n
  let F := fun a : Observation d n => (a,σ a.2)
  have hm : Measurable F := measurable_id.prodMk (hσ.comp measurable_snd)
  unfold deterministic
  rw [Measure.compProd_deterministic,Measure.map_map hm (obs_measurable _)]
  constructor
  · intro ht
    apply Measure.map_congr
    filter_upwards [ht] with ω hω
    exact Prod.ext rfl hω
  · intro he
    apply ae_of_ae_map (μ := ρ) (joint_measurable n).aemeasurable
      (p := fun a => a.2 = σ a.1.2)
    erw [he,ae_map_iff (hm.comp (obs_measurable _)).aemeasurable
      (measurableSet_eq_fun measurable_snd (hσ.comp measurable_fst.snd))]
    exact Eventually.of_forall fun _ => rfl

theorem selector_law (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d)
    (hσ : Measurable σ) (hf : ∀ y ∈ tangent d, σ y ∈ C.actions β y) :
    ∃! ρ, C.Admissible D β x ρ ∧ Cut.follows σ ρ := by
  obtain ⟨ρ,⟨ha,hu⟩,he⟩ := unique_law h hD hx (permitted hσ hf)
  have := ha.1
  refine ⟨ρ,⟨ha,(follows_iff hσ hf).mpr hu⟩,?_⟩
  rintro P ⟨hp,hq⟩
  have := hp.1
  exact he P ⟨hp,(follows_iff hσ hf).mp hq⟩

end Decision

theorem Proofs.causalRepresentation : CausalRepresentationGoal := by
  intro d D C hS h β x hx
  exact ⟨fun _ => Decision.represent h,fun _ => Decision.unique_law h hS.1 hx,
    fun _ => Decision.selector_law h hS.1 hx⟩

end Whittle
