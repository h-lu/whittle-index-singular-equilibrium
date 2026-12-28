/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SlackCost
public import Solutions.Proofs.StrictCut
public import Whittle.Scaling

/-! # Action changes and the cost of a quota imbalance -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {ν : ℝ} {b : Budget} {z : Pair d}

def changed (C : Cut d) (b : Budget) (z : Pair d) : V d :=
  vec fun i => fraction b z i (!C.high i)

theorem changed_nonneg (C : Cut d) (b : Budget) (z : Pair d) (i) :
    0 ≤ C.changed b z i := by simp only [changed,vec_apply,fraction]; positivity

theorem changed_eq (C : Cut d) (b : Budget) (z : Pair d) (i) :
    C.changed b z i = (C.changes z.1 z.2 i : ℝ) / b.N := by
  cases h : C.high i <;> simp [changed,changes,fraction,groupSize,h]

theorem changed_scaled (C : Cut d) (b : Budget) (z : Pair d) :
    C.changed b z = b.t • C.U b z.1 z.2 := by
  ext i
  rw [changed_eq,PiLp.smul_apply,smul_eq_mul,U,vec_apply,← mul_assoc,← sq,
    Budget.t,inv_pow,Real.sq_sqrt b.N_real.le,div_eq_inv_mul]

theorem s_abs (C : Cut d) (i) : |C.s i| = 1 := by
  cases h : C.high i <;> norm_num [s,H,bit,h,natReal]

theorem active_cell (C : Cut d) (h : Feasible b z.1 z.2) (i) :
    fraction b z i true = C.H i * proportions b z.1 i + C.s i * C.changed b z i := by
  have ht := fraction_mass h i
  rw [Fintype.sum_bool] at ht
  cases hi : C.high i <;> norm_num [s,H,changed,bit,hi,natReal]
  linarith

theorem changed_balance (C : Cut d) (h : Feasible b z.1 z.2) :
    dot C.s (C.changed b z) = b.alpha - dot C.H (proportions b z.1) := by
  have ht := fraction_active h
  simp_rw [C.active_cell h] at ht
  rw [sum_add_distrib] at ht
  exact eq_sub_of_add_eq' ht

theorem Singular.slack_cost (h : C.Singular D) (hS : D.Standard) (hν : ν ∈ C.prices D)
    (b : Budget) (z : Pair d) :
    slackCost D ν b z = dot (C.cost D ν) (C.changed b z) := by
  unfold slackCost dot
  apply sum_congr rfl
  intro i _
  have ht := h.slack hS hν i
  rw [Fintype.sum_bool]
  cases hi : C.high i <;> simp [cost,changed,hi] at ht ⊢ <;> simp [ht,mul_comm]

theorem Strict.minimum (hs : C.Strict D ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ C.cost D ν i := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (C.cost D ν) ⟨C.j,mem_univ _⟩
  exact ⟨_,hs.2 i,fun j => hi j (mem_univ _)⟩

theorem slack_lower (h : C.Singular D) (hS : D.Standard) (hν : ν ∈ C.prices D)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ i, a ≤ C.cost D ν i) (hz : Feasible b z.1 z.2) :
    a * |b.alpha - dot C.H (proportions b z.1)| ≤ slackCost D ν b z := by
  rw [← C.changed_balance hz,h.slack_cost hS hν,dot,dot]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ha).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,C.s_abs,one_mul,abs_of_nonneg (C.changed_nonneg b z i)]
  exact mul_le_mul_of_nonneg_right (hc i) (C.changed_nonneg _ _ _)

end Cut
end Whittle
