/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceBands

/-! # Passive indexability, all ties and the obstruction to nested optimal policies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Variance
variable {ν : ℝ} {k : Fin 5}

theorem charges (hk : Band k ν) (i : State 4) :
    arm.charged ν (arm.gh ν).2 i true - arm.charged ν (arm.gh ν).2 i false = table k ν i := by
  obtain ⟨z,hz,_⟩ := Arm.rule_pair stochastic recurrent ν (takeFirst k)
  rw [(bellman hk hz).gh_eq stochastic recurrent]
  exact advantage hz i

theorem opt (hk : Band k ν) (i : State 4) :
    (arm.optimalAction ν i false ↔ table k ν i ≤ 0) ∧
    (arm.optimalAction ν i true ↔ 0 ≤ table k ν i) := by
  rw [← charges hk i,← Arm.slack_iff stochastic recurrent,
    ← Arm.slack_iff stochastic recurrent,Arm.slack,Arm.slack,
    (Arm.gh_bellman stochastic recurrent ν).2,sub_eq_zero,sub_eq_zero,
    sub_nonpos,sub_nonneg]
  constructor
  · exact ⟨fun h => (le_max_right ..).trans_eq h,max_eq_left⟩
  · exact ⟨fun h => (le_max_left ..).trans_eq h,max_eq_right⟩

theorem passive_iff (ν : ℝ) (i : State 4) :
    arm.optimalAction ν i false ↔ prices i ≤ ν := by
  obtain ⟨k,hk⟩ := bands ν
  rw [(opt hk i).1,← not_lt,← not_lt (a := ν),(signs hk i).2.1]

theorem indices : arm.index = prices := by
  funext i
  exact (Arm.passive_least stochastic recurrent i).unique
    ⟨(passive_iff _ _).mpr le_rfl,fun ν h => (passive_iff ν i).mp h⟩

theorem ties (ν : ℝ) (i : State 4) :
    (arm.optimalAction ν i true ∧ arm.optimalAction ν i false) ↔
      ν = arm.index i ∨ (i = fourth ∧ ν = 0) := by
  obtain ⟨k,hk⟩ := bands ν
  rw [indices,(opt hk i).1,(opt hk i).2,and_comm,← le_antisymm_iff]
  exact (signs hk i).2.2

theorem standard : arm.Standard := by
  refine ⟨stochastic,recurrent,?_,?_⟩
  · intro ν ν' h i hi
    exact (passive_iff _ _).mpr (((passive_iff ν i).mp hi).trans h.le)
  · rw [indices]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [prices]

theorem zero_tie : arm.optimalAction 0 fourth true ∧ arm.optimalAction 0 fourth false :=
  (ties 0 fourth).mpr (.inr ⟨rfl,rfl⟩)

theorem half : arm.optimalAction (-ratio 1 2) fourth false ∧
    ¬arm.optimalAction (-ratio 1 2) fourth true := by
  have h := (passive_iff (-ratio 1 2) fourth).mpr (by norm_num [prices,fourth,ratio,natReal])
  refine ⟨h,fun hh => ?_⟩
  have := (ties _ _).mp ⟨hh,h⟩
  norm_num [indices,prices,fourth,ratio,natReal] at this

theorem not_nested : ¬ arm.Nested :=
  fun hn => hn.incompatible (by norm_num [ratio,natReal] : -ratio 1 2 < 0)
    fourth half.1 zero_tie.1

theorem costs (h₁ : 0 ≤ ν) (h₂ : ν < 1) :
    cut.cost arm ν = vec ![1-ν,21*ν/20,1+ν,21*ν/20] := by
  have hk : Band 1 ν := ⟨h₁,h₂⟩
  ext i
  have ha := charges hk i
  obtain ⟨z,hz,_⟩ := Arm.rule_pair stochastic recurrent ν (takeFirst 1)
  have he := (bellman hk hz).gh_eq stochastic recurrent
  rw [he] at ha
  rw [Cut.cost,vec_apply,Arm.slack,he,hz.2]
  fin_cases i <;> norm_num [Cut.high,cut,takeFirst,table] at ha ⊢ <;> linarith

theorem strict (ν : ℝ) (h : ν ∈ Set.Ioo (0:ℝ) 1) : cut.Strict arm ν := by
  constructor
  · rw [indices]
    exact h
  · rw [costs h.1.le h.2]
    intro i
    fin_cases i <;> norm_num <;> linarith [h.1,h.2]

theorem zero_price : 0 ∈ cut.prices arm := by
  norm_num [Cut.prices,indices,prices,cut]

theorem zero_cost : cut.cost arm 0 = vec ![1,0,1,0] := by
  norm_num [costs le_rfl one_pos]

end Variance
end Whittle
