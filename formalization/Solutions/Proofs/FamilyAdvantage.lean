/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyRows

/-! # A passive reference rule and its strictly decreasing activation advantage -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary
namespace Family
variable {lam χ ν : ℝ} {i : State 3}

theorem parameters.advantage_anti (h : parameters lam χ) : StrictAnti (advantage lam χ) := by
  intro ν μ hν
  have hs : max (-χ-ν) 0 - max (-χ-μ) 0 ≤ μ-ν := by
    rw [sub_le_iff_le_add,add_max]
    exact max_le_max (by linarith) (by linarith)
  have hm : max (1-μ) 0 ≤ max (1-ν) 0 := max_le_max_right _ (by linarith)
  have hp : 0 < d0 lam / (1+a) := div_pos h.d_pos (by linarith [a_pos])
  have hq : d0 lam / (1+a) < 1 := (div_lt_one (by linarith [a_pos])).mpr
    (by linarith [a_pos,h.d_lt])
  unfold advantage
  linarith only [hν,mul_lt_mul_of_pos_right hq (sub_pos.mpr hν),
    mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_left hm hp.le]

theorem parameters.advantage_zero (h : parameters lam χ) : advantage lam χ 0 = 0 := by
  rw [advantage,sub_zero,sub_zero,sub_zero,max_eq_left zero_le_one,
    max_eq_right (neg_nonpos.mpr h.chi_pos.le)]
  ring

def base (lam χ ν : ℝ) : Rule 3 := fun i => decide (i ≠ 1 ∧ ν < (arm lam χ).r true i)

def benefit (lam χ ν : ℝ) (i : State 3) :=
  if i = 1 then 0 else max ((arm lam χ).r true i - ν) 0

theorem base_charge (lam χ ν : ℝ) (v : V 3) (i : State 3) :
    (arm lam χ).charged ν v i (base lam χ ν i) =
      benefit lam χ ν i + dot ((arm lam χ).row i false) v := by
  by_cases hi : i = 1
  · subst i; simp [base,benefit,Arm.charged,arm,bit]
  have h0 : (arm lam χ).r false i = 0 := rfl
  by_cases hν : ν < (arm lam χ).r true i
  · simp [base,benefit,hi,hν,max_eq_left (sub_nonneg.mpr hν.le),Arm.charged,bit,unchanged _ _ hi]
  · simp [base,benefit,hi,hν,max_eq_right (sub_nonpos.mpr (le_of_not_gt hν)),Arm.charged,bit,h0]

theorem max_charge (lam χ ν : ℝ) (v : V 3) (hi : i ≠ 1) :
    max ((arm lam χ).charged ν v i false) ((arm lam χ).charged ν v i true) =
      benefit lam χ ν i + dot ((arm lam χ).row i false) v := by
  rw [active_diff _ _ _ _ hi]
  have he : (arm lam χ).charged ν v i false = dot ((arm lam χ).row i false) v := by
    simp [Arm.charged,arm,bit]
  rw [he,benefit,ite_eq_right hi,max_comm _ 0,add_comm _ (dot _ _),add_max,add_zero]

theorem advantage_identity (lam χ ν : ℝ) (z : ℝ × V 3)
    (hz : ∀ i, z.1 + z.2 i = benefit lam χ ν i + dot ((arm lam χ).row i false) z.2) :
    (arm lam χ).charged ν z.2 1 true - (arm lam χ).charged ν z.2 1 false =
      advantage lam χ ν := by
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz 2
  have he : z.2 0 - z.2 1 / 4 - 3 * z.2 2 / 4 =
      (max (1-ν) 0 - 3/4 * max (-χ-ν) 0)/(1+a) := by
    norm_num [a,benefit,dot,Fin.sum_univ_three,Arm.row,arm,row] at h₀ h₁ h₂ ⊢
    linarith only [h₀,h₁,h₂]
  rw [advantage,div_mul_eq_mul_div,mul_div_assoc,← he]
  norm_num [Arm.charged,arm,Arm.row,bit,dot,Fin.sum_univ_three,row]
  ring

theorem base_advantage (lam χ ν : ℝ) (z : ℝ × V 3)
    (hz : ruleEquation (arm lam χ) ν (base lam χ ν) z) :
    (arm lam χ).charged ν z.2 1 true - (arm lam χ).charged ν z.2 1 false =
      advantage lam χ ν :=
  advantage_identity _ _ _ _ fun i => (hz.2 i).trans (base_charge _ _ _ _ _)

end Family
end Whittle
