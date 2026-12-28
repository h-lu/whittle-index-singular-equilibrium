/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceRows

/-! # Five price regions and the exact two nontrivial advantage columns -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Variance

def prices : State 4 → ℝ := ![1,0,-1,-25/22]

def takeFirst (k : Fin 5) : Rule 4 := fun i => decide (i.val < k.val)

def Band (k : Fin 5) (ν : ℝ) : Prop :=
  ![1 ≤ ν, 0 ≤ ν ∧ ν < 1, -1 ≤ ν ∧ ν < 0, -25/22 ≤ ν ∧ ν < -1, ν < -25/22] k

def table (k : Fin 5) (ν : ℝ) : State 4 → ℝ :=
  ![1-ν, ![-1/20-ν,-21*ν/20,-700*ν/257,(1309-791*ν)/771,19/11-ν] k, -1-ν,
    ![-1/20-ν,-21*ν/20,35*ν/257,(-875-770*ν)/771,-25/22-ν] k]

variable {ν : ℝ} {k : Fin 5} {z : ℝ × V 4}

theorem bands (ν : ℝ) : ∃ k, Band k ν := by
  rcases le_or_gt 1 ν with h|h
  · exact ⟨0,h⟩
  rcases le_or_gt 0 ν with h'|h'
  · exact ⟨1,h',h⟩
  rcases le_or_gt (-1) ν with he|he
  · exact ⟨2,he,h'⟩
  rcases le_or_gt (-25/22) ν with hl|hl
  · exact ⟨3,hl,he⟩
  exact ⟨4,hl⟩

set_option maxHeartbeats 1800000 in
theorem advantage (hw : ruleEquation arm ν (takeFirst k) z) (i : State 4) :
    arm.charged ν z.2 i true - arm.charged ν z.2 i false = table k ν i := by
  have ha := hw.2 0
  have hb := hw.2 1
  have hc := hw.2 2
  have hd := hw.2 3
  have he := hw.1 0 rfl
  clear hw
  simp only [Arm.charged,dot,Fin.sum_univ_four,Arm.row_apply,entry] at ha hb hc hd ⊢
  fin_cases k <;>
    norm_num [takeFirst,bit,active,passive,arm] at ha hb hc hd <;>
    fin_cases i <;> norm_num [table,bit,active,passive,arm] <;> linarith

theorem signs (hk : Band k ν) (i : State 4) :
    (i.val < k.val ↔ ν < prices i) ∧
    (0 < table k ν i ↔ ν < prices i) ∧
    (table k ν i = 0 ↔ ν = prices i ∨ (i = fourth ∧ ν = 0)) := by
  fin_cases k <;> fin_cases i <;> norm_num [Band,prices,table,fourth] at hk ⊢ <;>
    grind

theorem bellman (hk : Band k ν) (hw : ruleEquation arm ν (takeFirst k) z) :
    arm.Bellman ν z := by
  refine ⟨hw.1,fun i => ?_⟩
  obtain ⟨hi,hp,_⟩ := signs hk i
  rw [← advantage hw i,sub_pos] at hp
  rw [hw.2,takeFirst]
  by_cases h : i.val < k.val
  · rw [decide_eq_true h,max_eq_right (hp.mpr (hi.mp h)).le]
  · rw [decide_eq_false h,max_eq_left (not_lt.mp fun e => h (hi.mpr (hp.mp e)))]

end Variance
end Whittle
