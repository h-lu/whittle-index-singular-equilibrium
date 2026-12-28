/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RetainedCorrection
public import Solutions.Proofs.SwitchedBounds

/-! # Uniform estimates for the unchanged lattice and the switched draws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice

theorem Proofs.addChanges : AddChangesGoal := by
  intro d D C ν i H R hR
  obtain ⟨ε,A,s,he,hA,ha⟩ := H.retained hR
  obtain ⟨B,hB,hb⟩ := H.switch_smooth hR
  obtain ⟨P,hP,hp⟩ := H.switch_kept hR
  let M := 1 + d + A + B + P
  have hM : 0 < M := by unfold M; positivity
  have ha' : A ≤ M := by unfold M; linarith
  have hd' : (d:ℝ) ≤ M := by unfold M; linarith
  have hb' : B ≤ M := by unfold M; linarith
  have hp' : P ≤ M := by unfold M; linarith
  refine ⟨ε,M,max s 3,he,hM,?_⟩
  intro b hw m l hf
  dsimp only
  intro ht
  have h₁ := size_one (C.X b m) (C.U b m l)
  have h₂ := size_pos (C.X b m) (C.U b m l)
  have h₃ := b.t_pos
  refine ⟨cut_cov_sum _ _ _ _,fun a hh => (ha b hw m l hf ht a hh).trans ?_,
    fun j k r => (Trial.changed_third C H.1.1 b m l j k r).trans ?_,
    (hb b hw m l hf).trans ?_,(hp b hw m l hf).trans ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
  · gcongr
    exact le_max_right _ _
  · gcongr
    exact le_max_right _ _

end Whittle
