/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyAdvantage

/-! # The exact passive thresholds and strict nesting of all optimal rules -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary
namespace Family
variable {lam χ ν : ℝ} {z : ℝ × V 3} {i : State 3}

theorem passive_advantage (hz : (arm lam χ).Bellman ν z)
    (he : z.1 + z.2 1 = (arm lam χ).charged ν z.2 1 false) :
    (arm lam χ).charged ν z.2 1 true - (arm lam χ).charged ν z.2 1 false =
    advantage lam χ ν := by
  apply advantage_identity
  intro i
  by_cases hi : i = 1
  · subst i; rw [he]; simp [benefit,Arm.charged,arm,bit]
  · rw [hz.2,max_charge _ _ _ _ hi]

theorem price_off (lam χ : ℝ) (hi : i ≠ 1) : ![1,0,-χ] i = (arm lam χ).r true i := by
  fin_cases i <;> norm_num [arm] at *

namespace parameters
variable (h : parameters lam χ)
include h

theorem base_optimum (hν : 0 ≤ ν) :
    (arm lam χ).optimalRule ν (base lam χ ν) := by
  obtain ⟨z,hz,_⟩ := Arm.rule_pair h.stochastic h.recurrent ν (base lam χ ν)
  refine ⟨z,⟨hz.1,fun i => ?_⟩,hz.2⟩
  by_cases hi : i = 1
  · subst i
    have ha := h.advantage_anti.antitone hν
    rw [h.advantage_zero,← base_advantage lam χ ν z hz,sub_nonpos] at ha
    rw [max_eq_left ha,hz.2]
    simp [base]
  · rw [max_charge _ _ _ _ hi,hz.2,base_charge]

theorem passive_one : (arm lam χ).optimalAction ν 1 false ↔ 0 ≤ ν := by
  constructor
  · rintro ⟨w,hw,he⟩
    by_contra! hn
    have hh := h.advantage_anti hn
    rw [h.advantage_zero,← passive_advantage hw he] at hh
    linarith [hw.bound 1 true]
  · intro ha
    simpa [base] using (h.base_optimum ha).action 1

theorem active_one (ha : (arm lam χ).optimalAction ν 1 true) : ν ≤ 0 := by
  obtain ⟨w,hw,he⟩ := ha
  by_contra! hn
  obtain ⟨z,hz,hf⟩ := (h.passive_one (ν := ν)).mpr hn.le
  rw [hz.unique hw h.stochastic h.recurrent] at hf
  have hh := h.advantage_anti hn
  rw [h.advantage_zero,← passive_advantage hw hf] at hh
  linarith

theorem passive_iff (ν : ℝ) (i) :
    (arm lam χ).optimalAction ν i false ↔ ![1,0,-χ] i ≤ ν := by
  by_cases hi : i = 1
  · subst i; exact h.passive_one
  rw [price_off lam χ hi]
  constructor
  · rintro ⟨w,hw,he⟩
    have hb := hw.bound i true
    rw [active_diff _ _ _ _ hi] at hb
    linarith
  · intro hν
    have hz := Arm.gh_bellman h.stochastic h.recurrent ν
    refine ⟨_,hz,?_⟩
    rw [hz.2,active_diff _ _ _ _ hi,max_eq_left (by linarith)]

theorem active_le (ha : (arm lam χ).optimalAction ν i true) : ν ≤ ![1,0,-χ] i := by
  by_cases hi : i = 1
  · subst i; exact h.active_one ha
  rw [price_off lam χ hi]
  obtain ⟨w,hw,he⟩ := ha
  rw [active_diff _ _ _ _ hi] at he
  linarith [hw.bound i false]

theorem indices : (arm lam χ).index = ![1,0,-χ] := by
  funext i
  exact (Arm.passive_least h.stochastic h.recurrent i).unique
    ⟨(h.passive_iff _ i).mpr le_rfl,fun ν ha => (h.passive_iff ν i).mp ha⟩

theorem nested : (arm lam χ).Nested := by
  apply (Arm.nested_iff h.stochastic h.recurrent).mpr
  intro i ν hi
  rw [h.indices] at hi
  exact fun ha => hi.not_ge (h.active_le ha)

theorem standard : (arm lam χ).Standard := by
  refine ⟨h.stochastic,h.recurrent,h.nested.indexable h.stochastic h.recurrent,?_⟩
  rw [h.indices]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith [h.chi_pos]

end parameters
end Family
end Whittle
