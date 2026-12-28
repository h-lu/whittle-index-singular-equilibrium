/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyIndex
public import Solutions.Proofs.StrictCut

/-! # The three slacks on the first prefix, including the zero price -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary
namespace Family
variable {lam χ ν : ℝ}

theorem threshold (i : State 3) : cut.high i = decide (i = 0) := by
  fin_cases i <;> rfl

namespace parameters
variable (h : parameters lam χ)
include h

theorem first_prefix (ha : 0 ≤ ν) (hb : ν < 1) : base lam χ ν = cut.high := by
  funext i
  rw [threshold]
  have hc : ¬ν < -χ := not_lt.mpr ((neg_nonpos.mpr h.chi_pos.le).trans ha)
  fin_cases i <;> norm_num [base,arm,hb,hc]

theorem first_cost (ha : 0 ≤ ν) (hb : ν < 1) :
    cut.cost (arm lam χ) ν = vec ![1-ν,-advantage lam χ ν,χ+ν] := by
  have hz := (Arm.optimalRule_iff h.stochastic h.recurrent).mp (h.base_optimum ha)
  have he := base_advantage _ _ _ _ hz
  rw [h.first_prefix ha hb] at hz
  have hi (i) : cut.cost (arm lam χ) ν i =
      (arm lam χ).charged ν ((arm lam χ).gh ν).2 i (cut.high i) -
        (arm lam χ).charged ν ((arm lam χ).gh ν).2 i (!cut.high i) := by
    rw [Cut.cost,vec_apply,Arm.slack,hz.2]
  ext i
  rw [hi,threshold]
  fin_cases i
  · change (arm lam χ).charged ν _ 0 true - (arm lam χ).charged ν _ 0 false = 1-ν
    rw [active_diff _ _ _ _ (by decide),add_sub_cancel_left]
    rfl
  · exact (neg_sub _ _).symm.trans (congrArg Neg.neg he)
  · change (arm lam χ).charged ν _ 2 false - (arm lam χ).charged ν _ 2 true = χ+ν
    rw [active_diff _ _ _ _ (by decide),show (arm lam χ).r true 2 = -χ from rfl]
    ring

theorem cost : cut.cost (arm lam χ) 0 = vec ![1,0,χ] := by
  rw [h.first_cost le_rfl one_pos,h.advantage_zero,neg_zero,sub_zero,add_zero]

theorem strict : cut.Strict (arm lam χ) (1/2) := by
  constructor
  · rw [h.indices]
    norm_num [cut]
  · intro i
    rw [h.first_cost (by norm_num) (by norm_num)]
    have hh := h.advantage_anti (by norm_num : (0:ℝ) < 1/2)
    rw [h.advantage_zero] at hh
    fin_cases i <;> norm_num <;> linarith [h.chi_pos]

theorem zero_price : 0 ∈ cut.prices (arm lam χ) := by
  rw [Cut.prices,h.indices]
  norm_num [cut]

end parameters
end Family
end Whittle
