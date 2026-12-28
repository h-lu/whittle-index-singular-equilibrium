/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OtherOrder
public import Solutions.Proofs.ConditionalConcentration

/-! # Conditional mean identities valid before and after an arbitrary hard-quota decision -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Variance Finset Concentration
namespace Support.Coins
variable {b : Budget}

def statistic (x : Pop 4 b) := dot (proportions b (counts x)) eta

theorem center_eta (x : Pop 4 b) (a : Move b) : dot (center arm x a) eta = cut.q := by
  rw [dot]
  simp_rw [center_coord stochastic,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  have he (i : Fin b.N) : (∑ j, arm.P (act a i) (x i) j * eta j) = cut.q :=
    eta_row (act a i) (x i)
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ b.N_real.ne']

theorem center_C (x : Pop 4 b) (a : Move b) : 11/100 ≤ center arm x a 3 := by
  rw [center_coord stochastic,le_div_iff₀ b.N_real,mul_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => c_lower (act a i) (x i)

theorem center_high (x : Pop 4 b) (a : Move b) : statistic x ≤ center arm x a 0 := by
  have ht := fraction_successor stochastic (z := executed x a) (move_feasible x a) 0
  rw [countNext_eq] at ht
  have he : center arm x a 0 = ∑ i, ∑ u, fraction b (executed x a) i u * arm.P u i 0 := by
    simpa only [center,vsum_apply,PiLp.smul_apply,smul_eq_mul] using ht
  rw [he]
  refine (fraction_dot (z := executed x a) (move_feasible x a) eta).symm.trans_le ?_
  refine sum_le_sum fun i _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ?_
  · rw [p_high]
    exact le_add_of_nonneg_right (ite_nonneg d_pos.le le_rfl)
  · unfold fraction
    positivity

theorem eta_near (x : Pop 4 b) (a : Move b) (y : Pop 4 b)
    (h : ‖proportions b (counts y) - center arm x a‖ < 1/100) :
    cut.q - 1/100 ≤ statistic y := by
  have hi (i) := (abs_le.mp ((abs_coord (proportions b (counts y)-center arm x a) i).trans h.le)).1
  simp only [PiLp.sub_apply] at hi
  have he := center_eta x a
  unfold statistic
  norm_num [dot,Fin.sum_univ_four,eta,pB,pC,cut] at he ⊢
  linarith [hi 0,hi 1,hi 2,hi 3]

theorem enough (x : Pop 4 b) (a : Move b) (y : Pop 4 b)
    (ha : b.alpha ≤ cut.q + 1/100) (hx : cut.q - 1/100 ≤ statistic x)
    (h : ‖proportions b (counts y)-center arm x a‖ < 1/100) :
    b.K-counts y 0 ≤ counts y 3 := by
  have hi (i) := (abs_le.mp ((abs_coord (proportions b (counts y)-center arm x a) i).trans h.le)).1
  simp only [PiLp.sub_apply] at hi
  have he : b.alpha ≤ proportions b (counts y) 0 + proportions b (counts y) 3 := by
    linarith [center_C x a,center_high x a,hi 0,hi 3]
  rw [Budget.alpha,proportions,vec_apply,vec_apply,← add_div,div_le_div_iff_of_pos_right b.N_real] at he
  have ht : b.K ≤ counts y 0 + counts y 3 := by exact_mod_cast he
  omega

end Support.Coins
end Whittle
