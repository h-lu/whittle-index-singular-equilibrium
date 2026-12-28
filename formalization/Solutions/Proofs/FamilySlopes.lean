/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyRows
public import Solutions.Proofs.DrawPolynomial

/-! # The asymmetric slope interval at and above the optimality threshold -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Support.Boundary
namespace Family

def plus (χ : ℝ) := (1+a*χ)/(1-a^2)
def minus (χ : ℝ) := (χ+a)/(1-a^2)

structure Safe (lam χ : ℝ) : Prop where
  param : parameters lam χ
  bound : (lam-a)/(1-a*lam) ≤ χ

theorem plus_eq (χ : ℝ) : plus χ = 1+a*minus χ := by
  unfold plus minus a
  ring

theorem minus_eq (χ : ℝ) : minus χ = χ+a*plus χ := by
  unfold plus minus a
  ring

namespace Safe
variable {lam χ : ℝ} (s : Safe lam χ)
include s

theorem lam_le : lam ≤ 1 := by
  have h := (div_le_iff₀ (sub_pos.mpr s.param.two_step_lt)).mp
    (s.bound.trans s.param.2.2.2)
  unfold a at h
  linarith

theorem d_plus : d0 lam * plus χ ≤ χ := by
  have h := (div_le_iff₀ (sub_pos.mpr s.param.two_step_lt)).mp s.bound
  unfold a at h
  unfold d0 plus a
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num)]
  linarith

theorem minus_le : minus χ ≤ plus χ := by
  unfold minus plus a
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith [s.param.2.2.2]

theorem d_minus : d0 lam * minus χ ≤ 1 :=
  (mul_le_mul_of_nonneg_left s.minus_le s.param.d_pos.le).trans (s.d_plus.trans s.param.2.2.2)

theorem minus_pos : 0 < minus χ := by
  unfold minus
  exact div_pos (add_pos s.param.chi_pos a_pos) (by norm_num [a])

theorem plus_pos : 0 < plus χ := s.minus_pos.trans_le s.minus_le

theorem stable : (a+d0 lam)*minus χ ≤ plus χ := by
  rw [d0,add_sub_cancel]
  exact (mul_le_of_le_one_left s.minus_pos.le s.lam_le).trans s.minus_le

theorem constant (b : Budget) (r : ℝ) : differences (-minus χ) (plus χ) b (fun _ => r) := by
  intro n _
  rw [sub_self]
  exact ⟨neg_nonpos.mpr s.minus_pos.le,s.plus_pos.le⟩

theorem change_bound {b : Budget} {f : ℕ → ℝ}
    (hf : differences (-minus χ) (plus χ) b f)
    {n : ℕ} {P : Polynomial ℝ} (hP : Bounded n P) (hn : n < b.N) :
    avg (coin (1/10+d0 lam) * P) f 0 - avg (coin (1/10) * P) f 0 ∈
      Set.Icc (-(d0 lam * minus χ)) χ := by
  have h := hP.diff hf (k := 0) (by omega)
  rw [change,add_sub_cancel_left]
  constructor
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left h.1 s.param.d_pos.le
  · exact (mul_le_mul_of_nonneg_left h.2 s.param.d_pos.le).trans s.d_plus

end Safe
end Family
end Whittle
