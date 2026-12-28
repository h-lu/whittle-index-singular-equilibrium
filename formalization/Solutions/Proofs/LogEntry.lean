/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogReturn
public import Solutions.Proofs.LogPath

/-! # The negative phase and (3.10) on every group-history event -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic LogArm

theorem Proofs.entry : EntryGoal := by
  intro r _ _
  refine ⟨threshold,duration,threshold_pos,duration_pos,0,?_⟩
  intro b _ hb ι ρ hρ n hn h g x hx ht
  obtain ⟨m,hm,hT⟩ := first_exists x
  refine ⟨m,hm,hT,?_⟩
  let P := fun y : Pop 4 b => hit r y ∨ Logarithmic.entry threshold (scaled y)
  have he := return_chance hb P (fun _ hv => .inr hv) hm ht
  have hg := group_chance hρ P hn m h g hx
  exact (show ρ.real (groupEvent n h g) / 2 = ρ.real (groupEvent n h g) * (1/2)
    by ring).trans_le ((mul_le_mul_of_nonneg_left he measureReal_nonneg).trans_eq hg.symm)

end Whittle
