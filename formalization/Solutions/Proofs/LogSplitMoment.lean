/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogSplit
public import Solutions.Proofs.LogSmallBall

/-! # Fluctuation caused by the hidden middle split -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support Support.Logarithmic
namespace LogArm
variable {b : Budget}

def imbalance (j : State 4) : ℝ :=
  (if j = 1 then 1 else 0) -
    ((if j = 1 then 1 else 0) + (if j = 2 then 1 else 0)) / 8

def mismatch (x : Pop 4 b) : ℝ := b.t⁻¹ * discrepancy (comp x)
def offset : V 2 := vec ![-29/42,-17/21]
def residual (x : Pop 4 b) := mismatch x • offset

theorem mismatch_eq (x : Pop 4 b) : mismatch x = b.t * ∑ i, imbalance (x i) := by
  have hn := b.N_real
  have ht := b.sqrt_pos
  simp only [mismatch,discrepancy,comp,proportions,vec_apply,Budget.t,imbalance,
    sum_sub_distrib,← sum_div,sum_add_distrib,sum_boole,counts,inv_inv]
  field_simp
  rw [Real.sq_sqrt hn.le]

theorem mismatch_sq (g : Groups b) : ∑ x, splitProb g x * (mismatch x)^2 ≤ 1 := by
  let p := fun i => κ (g i)
  have hp : Rows p := ⟨fun _ _ => κ_nonneg _ _,fun _ => κ_total _⟩
  have hz (t : State 3) : ∑ j, κ t j * imbalance j = 0 := by
    fin_cases t <;> norm_num [Fin.sum_univ_four,imbalance,κ,group]
  have hb (j : State 4) : |imbalance j| ≤ 1 := by fin_cases j <;> norm_num [imbalance]
  simp_rw [mismatch_eq]
  refine (hp.scaled p univ (fun _ j => imbalance j) (fun i => hz (g i))
    (fun _ => hb)).trans_eq ?_
  simp [b.N_real.ne']

theorem residual_sq (g : Groups b) : ∑ x, splitProb g x * ‖residual x‖^2 ≤ 2 := by
  have h : ‖offset‖^2 ≤ 2 := by
    norm_num [offset,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [residual,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc,← sum_mul]
  exact (mul_le_mul_of_nonneg_right (mismatch_sq g) (sq_nonneg ‖offset‖)).trans
    (by simpa using h)

theorem error_eq (hb : lattice b) (x y : Pop 4 b) :
    error x y = noise (rows x (topK Fin.val x)) univ y + residual x := by
  have hc : Concentration.center arm x (topK Fin.val x) = map (comp x) := by
    rw [Concentration.center,step_center stochastic x _ (wip_counts x),hb.alpha]
    rfl
  rw [noise_id,hc,map_xy (comp x) (counts_valid x).simplex,error,residual,mismatch,mul_smul,
    ← smul_add,offset]
  congr 1
  abel

end LogArm
end Whittle
