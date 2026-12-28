/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedEquilibria
public import Solutions.Proofs.PieceContraction

/-! # The rational row-diameter test on the three marginal regions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
theorem Arm.branch_e {d : ℕ} (D : Arm d) (k i j : State d) :
    D.branch k (e i) j = if i < k then D.P true i j - (D.P true k j - D.P false k j)
      else D.P false i j := by
  have hb : before (e i) k = if i < k then 1 else 0 := by
    simp [before,e_apply]
  rw [branch_apply,PiLp.sub_apply,linear_transpose_apply,hb]
  simp only [e_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,transition_apply,
    below,activeShift,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,row_apply]
  by_cases hi : i < k <;> simp [hi]

namespace Printed

set_option maxHeartbeats 2000000 in
theorem diameter_lt (t : Bool) (k i j : State 3) (h : i < j) :
    l1 ((arm t).branch k (e i) - (arm t).branch k (e j)) ≤ 2*(56/100) := by
  simp only [l1,Fin.sum_univ_three,PiLp.sub_apply,Arm.branch_e,entry]
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    fin_cases k <;> cases t <;> norm_num [active,passive]

theorem diameter (t : Bool) (k i j : State 3) :
    l1 ((arm t).branch k (e i) - (arm t).branch k (e j)) ≤ 2*(56/100) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact diameter_lt t k _ _ h
  · norm_num [l1]
  · rw [l1_sub_swap]; exact diameter_lt t k _ _ h

theorem contract (t : Bool) (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) (x y) (hx : simplex x)
    (hy : simplex y) : l1 ((arm t).fluid α x - (arm t).fluid α y) ≤ 56/100 * l1 (x-y) :=
  Arm.fluid_contract ha (diameter t) hx hy

theorem attraction (t : Bool) {α : ℝ} {p : V 3} (h : (arm t).Fixed α p) :
    (arm t).Uniform α p :=
  Arm.contract_uniform (stochastic t) h (by norm_num : (0:ℝ) ≤ 56/100) (by norm_num)
    (contract t α ⟨h.1.le,h.2.1.le⟩)

theorem uniform (t : Bool) : (arm t).Uniform (cut t).q (cut t).p :=
  attraction _ (singular t).1

end Printed
end Whittle
