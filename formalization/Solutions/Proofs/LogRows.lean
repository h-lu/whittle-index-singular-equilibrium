/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Logarithmic
public import Solutions.Proofs.Index

/-! # The exact positive rational arm in (3.2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic
namespace LogArm

theorem grouped_row (a : Bool) (i : State 4) :
    ∃ r s t : ℚ, 0 < r ∧ 1/48 ≤ s ∧ s ≤ 1 ∧ 0 < t ∧ r+s+t = 1 ∧
      arm.P a i = split r s t := by
  fin_cases i
  · refine ⟨37/48,1/48,10/48,?_⟩
    cases a <;> norm_num [arm,passive] <;> rfl
  · cases a
    · exact ⟨13/16,1/16,2/16,by norm_num [arm,passive]; rfl⟩
    · exact ⟨1/16,13/16,2/16,by norm_num [arm]; rfl⟩
  · refine ⟨41/336,293/336,2/336,?_⟩
    cases a <;> norm_num [arm,passive] <;> rfl
  · refine ⟨1/48,1/48,46/48,?_⟩
    cases a <;> norm_num [arm,passive] <;> rfl

theorem rational : arm.PositiveRational := by
  intro a i j
  obtain ⟨r,s,t,hr,hs,_,ht,_,he⟩ := grouped_row a i
  have hs' : 0 < s := by linarith
  rw [he]
  fin_cases j
  · exact ⟨by simp [split,hr],r,rfl⟩
  · exact ⟨by simp [split]; positivity,s/8,by norm_num [split]⟩
  · exact ⟨by simp [split]; positivity,7*s/8,by norm_num [split]⟩
  · exact ⟨by simp [split,ht],t,rfl⟩

theorem stochastic : arm.Stochastic := by
  refine ⟨by decide,fun i a => ⟨fun j => (rational a i j).1.le,?_⟩⟩
  obtain ⟨r,s,t,_,_,_,_,hs,he⟩ := grouped_row a i
  have h : (r:ℝ)+s+t = 1 := by exact_mod_cast hs
  simp only [mass,Fin.sum_univ_four,Arm.row_apply,he]
  norm_num [split]
  linarith

theorem recurrent : arm.Recurrent := by
  intro f
  refine ⟨1,one_pos,fun i j => ?_⟩
  rw [pow_one]
  exact (rational (f i) i j).1

theorem middle_bounds (a : Bool) (i : State 4) :
    1/384 ≤ arm.P a i 1 ∧ arm.P a i 1 ≤ 1/8 := by
  obtain ⟨r,s,t,_,hl,hu,_,_,he⟩ := grouped_row a i
  have h₁ : (1:ℝ)/48 ≤ s := by
    simpa using (show (((1/48:ℚ) : ℝ)) ≤ s from Rat.cast_le.mpr hl)
  have h₂ : (s:ℝ) ≤ 1 := by exact_mod_cast hu
  rw [he]
  simp [split]
  constructor <;> linarith

theorem passive_row (i : State 4) : arm.P false i = passive i := rfl

theorem unchanged {i : State 4} (hi : i ≠ 1) (a : Bool) :
    arm.P a i = passive i := by
  cases a
  · rfl
  · change (if i = 1 then _ else passive i) = _
    rw [ite_eq_right hi]

theorem active_diff (ν : ℝ) (h : V 4) {i : State 4} (hi : i ≠ 1) :
    arm.charged ν h i true = arm.charged ν h i false + (arm.r true i - ν) := by
  have h0 : arm.r false i = 0 := rfl
  simp only [Arm.charged,Arm.row,unchanged hi,h0]
  norm_num [bit]
  ring

theorem q_eq : cut.q = 7/48 := rfl
theorem q_pos : 0 < cut.q := by norm_num [q_eq]
theorem q_lt : cut.q < 1 := by norm_num [q_eq]

theorem lattice.alpha {b : Budget} (hb : lattice b) : b.alpha = cut.q := by
  have h : (48:ℝ)*b.K = 7*b.N := by exact_mod_cast hb.2
  rw [Budget.alpha,q_eq,div_eq_div_iff b.N_real.ne' (by norm_num)]
  linarith

end LogArm
end Whittle
