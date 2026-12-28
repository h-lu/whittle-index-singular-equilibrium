/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Prices

/-! # Action ties and extreme prices without an indexability assumption -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {ν : ℝ} {i : State d} {a : Bool}

theorem optimal_closed (hD : D.Stochastic) (hR : D.Recurrent) (i : State d) (a : Bool) :
    IsClosed {ν | D.optimalAction ν i a} := by
  simp_rw [← slack_iff hD hR]
  exact isClosed_eq (slack_continuous hD hR i a) continuous_const

theorem action_of_not (hD : D.Stochastic) (hR : D.Recurrent)
    (hn : ¬ D.optimalAction ν i a) : D.optimalAction ν i (!a) := by
  obtain ⟨f,hf⟩ := optimal_exists hD hR ν
  have h := hf.action i
  have he : f i = !a := by
    have : f i ≠ a := fun h' => hn (h' ▸ h)
    cases a <;> cases hi : f i <;> simp_all
  rwa [← he]

theorem constant_rule (hD : D.Stochastic) (hR : D.Recurrent) (a : Bool) :
    ∃ M : ℝ, 0 < M ∧ ∀ ν, M ≤ (if a then -ν else ν) →
      D.optimalRule ν (fun _ => a) ∧ ∀ i, ¬ D.optimalAction ν i (!a) := by
  obtain ⟨z,he,_⟩ := rule_pair hD hR 0 (fun _ => a)
  let δ (i : State d) := D.charged 0 z.2 i (!a) - D.charged 0 z.2 i a
  let M := 1 + ∑ i, |δ i|
  have hpos : 0 < M := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨M,hpos,fun ν hν => ?_⟩
  let w : ℝ × V d := (z.1 - ν * bit a, z.2)
  have hw : ruleEquation D ν (fun _ => a) w := by
    refine ⟨he.1,fun i => ?_⟩
    have h := he.2 i
    simp only [w,charged] at h ⊢
    linarith
  have hlt (i : State d) : D.charged ν w.2 i (!a) < w.1 + w.2 i := by
    have hb := (le_abs_self (δ i)).trans (single_le_sum (f := fun j => |δ j|)
      (fun j _ => abs_nonneg _) (mem_univ i))
    have hl : δ i < if a then -ν else ν :=
      lt_of_lt_of_le ((lt_one_add _).trans_le' hb) hν
    rw [hw.2]
    cases a <;> simp [δ,w,charged,bit] at hl ⊢ <;> linarith
  have hz := rule_bellman hw (fun i b => by
    by_cases hb : b = a
    · subst b; exact (hw.2 i).ge
    have : b = !a := by cases a <;> cases b <;> simp_all
    rw [this]; exact (hlt i).le)
  refine ⟨⟨w,hz,hw.2⟩,fun i ha => ?_⟩
  obtain ⟨u,hu,h⟩ := ha
  rw [hu.unique hz hD hR] at h
  exact (hlt i).ne h.symm

theorem extremes (hD : D.Stochastic) (hR : D.Recurrent) :
    ∃ M : ℝ, 0 < M ∧ (D.optimalRule (-M) (fun _ => true) ∧
      ∀ i, ¬ D.optimalAction (-M) i false) ∧
      (D.optimalRule M (fun _ => false) ∧ ∀ i, ¬ D.optimalAction M i true) := by
  obtain ⟨A,ha,hA⟩ := constant_rule hD hR true
  obtain ⟨B,hb,hB⟩ := constant_rule hD hR false
  exact ⟨A+B,add_pos ha hb,hA _ (by simp; linarith),hB _ (by simp; linarith)⟩

end Arm
end Whittle
