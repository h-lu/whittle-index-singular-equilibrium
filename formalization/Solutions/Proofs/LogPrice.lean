/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogRows

/-! # The passive Poisson response and strict advantage crossing in §3.1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic
namespace LogArm

def witness : V 4 := (1/8 : ℝ) • vec ![-6,3,21,-18]

theorem witness_mass : mass witness = 0 := by
  norm_num [mass,witness,Fin.sum_univ_four,PiLp.smul_apply]

theorem witness_equation :
    linear (1 - passive).transpose witness = arm.row 1 true - arm.row 1 false := by
  ext k
  rw [linear_transpose_apply]
  fin_cases k <;> norm_num [Matrix.one_apply,
    witness,PiLp.smul_apply,Fin.sum_univ_four,arm,Arm.row,passive,split]

theorem wedge {ν μ : ℝ} (hl : ν < μ) (k : ℝ) :
    0 ≤ max (k-ν) 0 - max (k-μ) 0 ∧ max (k-ν) 0 - max (k-μ) 0 ≤ μ-ν := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_right _ (by linarith))
  · rw [sub_le_iff_le_add,add_max]
    exact max_le_max (by linarith) (by linarith)

theorem advantage_anti : StrictAnti advantage := by
  intro ν μ h
  have h₁ := (wedge h 1).2
  have h₂ := (wedge h (-1)).1
  have h₃ : max (-2-ν) 0 - max (-2-μ) 0 ≤ max (-1-ν) 0 - max (-1-μ) 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  unfold advantage
  linarith

theorem advantage_zero : advantage 0 = 0 := by norm_num [advantage]

def baseRule (ν : ℝ) : Rule 4 := fun i => decide (i ≠ 1 ∧ ν < arm.r true i)
def benefit (ν : ℝ) (i : State 4) := if i = 1 then 0 else max (arm.r true i - ν) 0

theorem base_charge (ν : ℝ) (h : V 4) (i : State 4) :
    arm.charged ν h i (baseRule ν i) = benefit ν i + dot (arm.row i false) h := by
  by_cases hi : i = 1
  · subst i
    simp [baseRule,benefit,Arm.charged,arm,bit]
  have h0 : arm.r false i = 0 := rfl
  by_cases hν : ν < arm.r true i
  · simp [baseRule,benefit,hi,hν,max_eq_left (sub_nonneg.mpr hν.le)]
    rw [active_diff _ _ hi]
    simp [Arm.charged,h0,bit,add_comm]
  · simp [baseRule,benefit,hi,hν,max_eq_right (sub_nonpos.mpr (le_of_not_gt hν)),
      Arm.charged,h0,bit]

theorem witness_test (h : V 4) :
    dot (arm.row 1 true) h - dot (arm.row 1 false) h =
      ∑ i, witness i * (h i - dot (arm.row i false) h) := by
  rw [dot_comm _ h,dot_comm _ h,← dot_sub,← witness_equation]
  simp only [dot,linear_transpose_apply,Matrix.sub_apply,Matrix.one_apply,
    Arm.row_apply,passive_row,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem advantage_identity (ν : ℝ) (z : ℝ × V 4)
    (h : ∀ i, z.1 + z.2 i = benefit ν i + dot (arm.row i false) z.2) :
    arm.charged ν z.2 1 true - arm.charged ν z.2 1 false = advantage ν := by
  have ht : dot (arm.row 1 true) z.2 - dot (arm.row 1 false) z.2 =
      ∑ i, witness i * benefit ν i := by
    rw [witness_test]
    have he (i) : z.2 i - dot (arm.row i false) z.2 = benefit ν i - z.1 := by linarith [h i]
    simp_rw [he,mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← mass,witness_mass, zero_mul,sub_zero]
  norm_num [Fin.sum_univ_four,witness,PiLp.smul_apply, benefit,arm,Arm.charged,bit,advantage] at ht ⊢
  linarith

theorem price_witness : PriceWitnessGoal := by
  refine ⟨witness_mass,witness_equation,advantage_anti,advantage_zero,fun ν z hz => ?_⟩
  exact advantage_identity ν z fun i => (hz.2 i).trans (base_charge ν _ _)

end LogArm
theorem Proofs.priceWitness : PriceWitnessGoal := LogArm.price_witness

end Whittle
