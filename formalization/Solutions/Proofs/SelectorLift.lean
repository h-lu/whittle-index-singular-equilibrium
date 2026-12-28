/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SelectorBound

/-! # Lifting a projected minimizing selector to a balanced full law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {σ : Selector d}

theorem Support.BranchData.lift (H : BranchData C D ν .optimum)
    (hσ : C.LinearSelects D ν β σ) :
    ∃ ρ ∈ C.occupations D ν β, ∀ᵐ z ∂ρ, z.2 = σ z.1 := by
  let P := C.traceLaw D ν β σ
  let Q := fun n => graphLaw σ (P n)
  have hp (n) : IsProbabilityMeasure (P n) := (H.trace_info hσ n).1
  have hq (n) : IsProbabilityMeasure (Q n) := graphLaw_prob hσ.1.1
  obtain ⟨B,hB,hb⟩ := H.trace_bound hσ
  obtain ⟨φ,ρ,hφ,hw,hi,_⟩ := meanLaw_compact hq hB hb
  have he (n) : ((Q n).prod (C.noise D)).map (C.successor D) = (Q (n+1)).fst := by
    rw [show (Q (n+1)).fst = P (n+1) from graphLaw_fst hσ.1.1 _]
    exact C.graphLaw_step D hσ.1.1 (P n)
  have hc : IsClosed {z : V d × V d | z.1 ∈ tangent d} :=
    (tangent d).isClosed_of_finiteDimensional.preimage continuous_fst
  have ht (n) : ∀ᵐ z ∂Q n, z.1 ∈ tangent d :=
    (ae_map_iff (measurable_id.prodMk hσ.1.1).aemeasurable hc.measurableSet).mpr
      (H.trace_info hσ n).2.1
  have ha := hw.closed hc (fun _ => meanLaw_ae ht _)
  have := (H.invariant β).1
  have := graphLaw_prob (μ := projectedLaw C D ν β .optimum) hσ.1.1
  let F := fun z : V d × V d => (C.proj D z.1,z.2)
  have hf : Continuous F := ((C.proj D).continuous.comp continuous_fst).prodMk continuous_snd
  have hu := hw.fixed_mean hf (H.trace_graph hσ)
  have hs : MeasurableSet {z : V d × V d | z.2 = σ z.1} :=
    measurableSet_eq_fun measurable_snd (hσ.1.1.comp measurable_fst)
  have hv : ∀ᵐ z ∂ρ.map F, z.2 = σ z.1 := by
    rw [hu]
    exact (ae_map_iff (measurable_id.prodMk hσ.1.1).aemeasurable hs).mpr
      (ae_of_all _ fun _ => rfl)
  have hz : ∀ᵐ z ∂ρ, z.2 = σ z.1 :=
    ((ae_map_iff hf.aemeasurable hs).mp hv |>.and ha).mono fun z h =>
      h.1.trans (hσ.2 z.1 h.2).1
  exact ⟨ρ,⟨hw.1,(hi.mono' measurable_fst.aestronglyMeasurable
    (ae_of_all _ norm_fst_le)).norm.add (hi.mono' measurable_snd.aestronglyMeasurable
      (ae_of_all _ norm_snd_le)).norm,
    (ha.and hz).mono fun z h => ⟨h.1,h.2.symm ▸ hσ.1.2 z.1 h.1⟩,
    Cut.balance_limit hq he hφ hw⟩,hz⟩

end Whittle
