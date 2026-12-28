/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SquareCost
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Composition of realized couplings by conditional independence -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

theorem SqBound.pull {E Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ξ → E} {A : ℝ} {T : Ω → Ξ}
    (h : SqBound ν f A) (hf : Measurable f) (ht : Measurable T) (he : μ.map T = ν) :
    SqBound μ (fun x => f (T x)) A := by
  subst ν
  have hm : Measurable (fun y => ‖f y‖^2) := by fun_prop
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mp h.1,
    (integral_map ht.aemeasurable hm.aestronglyMeasurable).symm.trans_le h.2⟩

namespace Support.RMS
variable {d : ℕ} {μ ν σ : Measure (V d)} {a b : ℝ}

theorem mono (h : RMS μ ν a) (hab : a ≤ b) : RMS μ ν b := by
  obtain ⟨ha,ρ,hp,hi,hc⟩ := h
  exact ⟨ha.trans hab,ρ,hp,hi,hc.trans (pow_le_pow_left₀ ha hab _)⟩

theorem join {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ρ τ : Measure (E × E)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    (he : ρ.snd = τ.fst) :
    ∃ ζ : Measure (E × (E × E)), IsProbabilityMeasure ζ ∧
      ζ.map (fun z => (z.2.1,z.1)) = ρ ∧ ζ.map (fun z => (z.1,z.2.2)) = τ := by
  let η := ρ.map Prod.swap
  let κ := η.condKernel
  let κ' := τ.condKernel
  let ζ := τ.fst ⊗ₘ (κ ×ₖ κ')
  have ha : η.fst = τ.fst := Measure.fst_map_swap.trans he
  have hb : ζ.map (Prod.map id Prod.fst) = η := by
    unfold ζ
    rw [← Measure.compProd_map measurable_fst,← Kernel.fst_eq,Kernel.fst_prod,← ha]
    exact η.disintegrate κ
  have hc : ζ.map (Prod.map id Prod.snd) = τ := by
    unfold ζ
    rw [← Measure.compProd_map measurable_snd,← Kernel.snd_eq,Kernel.snd_prod]
    exact τ.disintegrate κ'
  refine ⟨ζ,inferInstance,?_,hc⟩
  change ζ.map (Prod.swap ∘ Prod.map id Prod.fst) = ρ
  rw [← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),hb,
    show η = ρ.map Prod.swap from rfl,Measure.map_map measurable_swap measurable_swap]
  exact Measure.map_id

theorem trans (h : RMS μ ν a) (g : RMS ν σ b) : RMS μ σ (2*(a+b)) := by
  obtain ⟨ha,ρ,⟨hp,hμ,hν⟩,hi,hu⟩ := h
  obtain ⟨hb,τ,⟨hq,hν',hσ⟩,hj,hv⟩ := g
  obtain ⟨ζ,hζ,h1,h2⟩ := join ρ τ (hν.trans hν'.symm)
  let F := fun z : V d × V d => z.1-z.2
  have hm : Measurable F := by unfold F; fun_prop
  have hx := SqBound.pull (show SqBound ρ F (a^2) from ⟨hi,hu⟩) hm (by fun_prop) h1
  have hy := SqBound.pull (show SqBound τ F (b^2) from ⟨hj,hv⟩) hm (by fun_prop) h2
  have hl : SqBound ζ (fun z => z.2.1 - z.2.2) (2*(a^2+b^2)) := by
    simpa only [F,sub_add_sub_cancel] using hx.add hy (by unfold F; fun_prop)
  rw [← hμ,← hσ,← h1,← h2,Measure.fst_map_prodMk (by fun_prop) (by fun_prop),
    Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]
  exact SqBound.rms (by fun_prop) (by fun_prop) hl (by positivity) (by nlinarith)

end Support.RMS
end Whittle
