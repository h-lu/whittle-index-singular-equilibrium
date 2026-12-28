/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogPrice

/-! # Exact thresholds, including ties at all four prices -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic
namespace LogArm

variable {ν : ℝ} {i : State 4} {z : ℝ × V 4}

theorem max_charge (hi : i ≠ 1) (ν : ℝ) (h : V 4) :
    max (arm.charged ν h i false) (arm.charged ν h i true) =
      benefit ν i + dot (arm.row i false) h := by
  rw [active_diff _ _ hi]
  have he : arm.charged ν h i false = dot (arm.row i false) h := by
    simp [Arm.charged,bit,arm]
  rw [he,benefit,ite_eq_right hi,max_comm _ 0,add_comm _ (dot _ _),add_max,add_zero]

theorem passive_advantage (hz : arm.Bellman ν z)
    (he : z.1 + z.2 1 = arm.charged ν z.2 1 false) :
    arm.charged ν z.2 1 true - arm.charged ν z.2 1 false = advantage ν := by
  apply advantage_identity
  intro i
  by_cases hi : i = 1
  · subst i; rw [he]; simp [benefit,Arm.charged,arm,bit]
  · rw [hz.2,max_charge hi]

theorem base_optimum (hν : 0 ≤ ν) : arm.optimalRule ν (baseRule ν) := by
  obtain ⟨z,hz,_⟩ := Arm.rule_pair stochastic recurrent ν (baseRule ν)
  have he (i) := (hz.2 i).trans (base_charge ν z.2 i)
  refine ⟨z,⟨hz.1,fun i => ?_⟩,hz.2⟩
  by_cases hi : i = 1
  · subst i
    have h := advantage_anti.antitone hν
    rw [advantage_zero,← advantage_identity ν z he,sub_nonpos] at h
    rw [max_eq_left h,hz.2]
    simp [baseRule]
  · rw [max_charge hi, he]

theorem passive_one : arm.optimalAction ν 1 false ↔ 0 ≤ ν := by
  constructor
  · rintro ⟨w,hw,he⟩
    by_contra! h
    have hh := advantage_anti h
    rw [advantage_zero,← passive_advantage hw he] at hh
    linarith [hw.bound 1 true]
  · intro h
    simpa [baseRule] using (base_optimum h).action 1

theorem active_one : arm.optimalAction ν 1 true ↔ ν ≤ 0 := by
  constructor
  · rintro ⟨w,hw,he⟩
    by_contra! h
    obtain ⟨z,hz,hf⟩ := (passive_one (ν := ν)).mpr h.le
    rw [hz.unique hw stochastic recurrent] at hf
    have hh := advantage_anti h
    rw [advantage_zero,← passive_advantage hw hf] at hh
    linarith
  · intro h
    rcases h.eq_or_lt with rfl|h
    · obtain ⟨w,hw,he⟩ := passive_one.mpr (le_refl 0)
      exact ⟨w,hw,he.trans (sub_eq_zero.mp
        ((passive_advantage hw he).trans advantage_zero)).symm⟩
    · exact Arm.action_of_not (a := false) stochastic recurrent (mt passive_one.mp h.not_ge)

def prices : State 4 → ℝ := ![1,0,-1,-natReal 2]

theorem price_off (hi : i ≠ 1) : prices i = arm.r true i := by
  fin_cases i <;> norm_num [arm,prices,natReal] at *

theorem passive_iff (ν : ℝ) (i) : arm.optimalAction ν i false ↔ prices i ≤ ν := by
  by_cases hi : i = 1
  · subst i; exact passive_one
  rw [price_off hi]
  constructor
  · rintro ⟨w,hw,he⟩
    have hb := hw.bound i true
    rw [active_diff _ _ hi] at hb
    linarith
  · intro hν
    have hz := Arm.gh_bellman stochastic recurrent ν
    refine ⟨_,hz,?_⟩
    rw [hz.2,active_diff _ _ hi,max_eq_left (by linarith)]

theorem active_iff (ν : ℝ) (i) : arm.optimalAction ν i true ↔ ν ≤ prices i := by
  by_cases hi : i = 1
  · subst i; exact active_one
  rw [price_off hi]
  constructor
  · rintro ⟨w,hw,he⟩
    rw [active_diff _ _ hi] at he
    linarith [hw.bound i false]
  · intro hν
    have hz := Arm.gh_bellman stochastic recurrent ν
    refine ⟨_,hz,?_⟩
    rw [hz.2,active_diff _ _ hi,max_eq_right (by linarith)]

theorem indices : arm.index = prices := by
  funext i
  exact (Arm.passive_least stochastic recurrent i).unique
    ⟨(passive_iff _ _).mpr le_rfl,fun ν h => (passive_iff ν i).mp h⟩

theorem nested : arm.Nested := by
  apply (Arm.nested_iff stochastic recurrent).mpr
  intro i ν h
  rw [indices] at h
  exact mt (active_iff _ _).mp h.not_ge

theorem standard : arm.Standard := by
  refine ⟨stochastic,recurrent,nested.indexable stochastic recurrent,?_⟩
  rw [indices]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [prices,natReal]

end LogArm
end Whittle
