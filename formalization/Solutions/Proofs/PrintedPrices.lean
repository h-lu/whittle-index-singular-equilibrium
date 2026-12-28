/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedRows

/-! # The charged inequalities on all four half-open price intervals -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Printed
variable {t : Bool} {ν : ℝ} {k : Fin 4} {z : ℝ × V 3}

def takeFirst (k : Fin 4) : Rule 3 := fun i => decide (i.val < k.val)
def Zone (t : Bool) (k : Fin 4) (ν : ℝ) :=
  ∀ i : State 3, i.val < k.val ↔ ν < prices t i

theorem zone_exists (t : Bool) (ν : ℝ) : ∃ k, Zone t k ν := by
  obtain ⟨h₂,h₁⟩ := price_order t
  by_cases h : ν < prices t 0
  · by_cases h' : ν < prices t 1
    · by_cases h'' : ν < prices t 2
      · exact ⟨3,by intro i; fin_cases i <;> norm_num [h,h',h'']⟩
      · exact ⟨2,by intro i; fin_cases i <;> norm_num [h,h',h'']⟩
    · have h'' := mt (fun a => lt_trans a h₂) h'
      exact ⟨1,by intro i; fin_cases i <;> norm_num [h,h',h'']⟩
  · have h' := mt (fun a => lt_trans a h₁) h
    have h'' := mt (fun a => lt_trans a h₂) h'
    exact ⟨0,by intro i; fin_cases i <;> norm_num [h,h',h'']⟩

set_option maxHeartbeats 4000000 in
theorem signs (hz : Zone t k ν) (hw : ruleEquation (arm t) ν (takeFirst k) z) (i : State 3) :
    if i.val < k.val then (arm t).charged ν z.2 i false < (arm t).charged ν z.2 i true
    else (arm t).charged ν z.2 i true ≤ (arm t).charged ν z.2 i false := by
  have ha := hw.2 0
  have hb := hw.2 1
  have hc := hw.2 2
  have hd := hw.1 0 rfl
  have he := hz 0
  have hf := hz 1
  have hg := hz 2
  clear hw hz
  simp only [Arm.charged,dot,Fin.sum_univ_three,Arm.row_apply,entry] at ha hb hc ⊢
  cases t <;> fin_cases k <;>
    norm_num [takeFirst,prices,bit,active,passive,arm] at ha hb hc he hf hg <;>
    fin_cases i <;> norm_num [arm,bit,active,passive] <;> linarith

theorem bellman (hz : Zone t k ν) (hw : ruleEquation (arm t) ν (takeFirst k) z) :
    (arm t).Bellman ν z := by
  refine ⟨hw.1,fun i => ?_⟩
  have hi := signs hz hw i
  rw [hw.2,takeFirst]
  split at hi
  · rename_i h
    rw [decide_eq_true h,max_eq_right hi.le]
  · rename_i h
    rw [decide_eq_false h,max_eq_left hi]

theorem passive_iff (t : Bool) (ν : ℝ) (i : State 3) :
    (arm t).optimalAction ν i false ↔ prices t i ≤ ν := by
  obtain ⟨k,hk⟩ := zone_exists t ν
  obtain ⟨z,hz,_⟩ := Arm.rule_pair (stochastic t) (recurrent t) ν (takeFirst k)
  have hb := bellman hk hz
  rw [← not_lt,← hk i]
  constructor
  · rintro ⟨w,hw,he⟩ hi
    rw [hw.unique hb (stochastic t) (recurrent t)] at he
    have hh := signs hk hz i
    rw [ite_eq_left hi,← he] at hh
    exact (hb.bound i true).not_gt hh
  · intro hi
    exact ⟨z,hb,by rw [hz.2,takeFirst,decide_eq_false hi]⟩

theorem indices (t : Bool) : (arm t).index = prices t := by
  funext i
  exact (Arm.passive_least (stochastic t) (recurrent t) i).unique
    ⟨(passive_iff _ _ _).mpr le_rfl,fun ν h => (passive_iff t ν i).mp h⟩

theorem standard (t : Bool) : (arm t).Standard := by
  refine ⟨stochastic t,recurrent t,?_,?_⟩
  · intro ν ν' h i hi
    exact (passive_iff _ _ _).mpr (((passive_iff t ν i).mp hi).trans h.le)
  · rw [indices]
    intro i j
    cases t <;> fin_cases i <;> fin_cases j <;> norm_num [prices]

theorem middle_zone (t : Bool) : Zone t 1 (middle t) := by
  intro i
  cases t <;> fin_cases i <;> norm_num [middle,prices]

end Printed
end Whittle
