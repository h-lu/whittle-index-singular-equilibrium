/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedTail

/-! # Exact three-step comparisons for the priority and split controls -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Printed

def start : V 3 := vec ![-1,0,1]
def move : V 3 := vec ![0,1/2,1/2]

theorem start_mem : start ∈ tangent 3 := by
  norm_num [mem_tangent,mass,Fin.sum_univ_three,start]

theorem move_allowed (t : Bool) : move ∈ (cut t).actions 0 start := by
  constructor
  · intro i; fin_cases i <;> norm_num [move]
  · rw [H_eq]
    norm_num [Cut.s,Cut.H,Cut.high,cut_j,bit,natReal,move,start,dot,Fin.sum_univ_three]

theorem drift_entry (t : Bool) (x u : V 3) (i : State 3) :
    (cut t).drift (arm t) x u i =
      x 0 * (arm t).P true 0 i + x 1 * (arm t).P false 1 i + x 2 * (arm t).P false 2 i +
      (u 0 * ((arm t).P false 0 i - (arm t).P true 0 i) +
       u 1 * ((arm t).P true 1 i - (arm t).P false 1 i) +
       u 2 * ((arm t).P true 2 i - (arm t).P false 2 i)) := by
  rw [Cut.drift,PiLp.add_apply,Cut.A_apply,Cut.B_apply,vsum_apply]
  norm_num [Fin.sum_univ_three,Cut.high,cut_j,Cut.change,Arm.row_apply]

theorem f_entry (t : Bool) (x : V 3) (i : State 3) :
    (cut t).f (arm t) 0 x i =
      x 0 * (arm t).P true 0 i + x 1 * (arm t).P false 1 i + x 2 * (arm t).P false 2 i +
      (max (x 0) 0 * ((arm t).P false 0 i - (arm t).P true 0 i) +
       max (-x 0) 0 * ((arm t).P true 1 i - (arm t).P false 1 i)) := by
  rw [Cut.f,drift_entry,w_eq]
  norm_num [e_apply]

set_option maxHeartbeats 1200000 in
theorem priority_lower (t : Bool) :
    6003/10000 < ∑ i ∈ range 3,
      (cut t).wCost (arm t) (middle t) 0 (((cut t).f (arm t) 0)^[i] start) := by
  simp only [sum_range_succ,sum_range_zero,Function.iterate_succ_apply',
    Function.iterate_zero_apply,wCost_eq,f_entry,entry]
  cases t <;> norm_num [start,active,passive,changeCost,max_def]

set_option maxHeartbeats 1200000 in
theorem split_upper (t : Bool) :
    dot ((cut t).cost (arm t) (middle t)) move +
      (∑ i ∈ range 2, (cut t).wCost (arm t) (middle t) 0 (((cut t).f (arm t) 0)^[i]
        ((cut t).drift (arm t) start move))) < 576/1000 := by
  simp only [sum_range_succ,sum_range_zero,Function.iterate_succ_apply',
    Function.iterate_zero_apply,wCost_eq,cost_eq,dot,Fin.sum_univ_three,f_entry,drift_entry,entry]
  cases t <;> norm_num [start,move,active,passive,changeCost,max_def]

set_option maxHeartbeats 2400000 in
theorem split_size (t : Bool) :
    l1 (((cut t).f (arm t) 0)^[2] ((cut t).drift (arm t) start move)) < 366/10000 := by
  simp only [l1,Fin.sum_univ_three,Function.iterate_succ_apply',
    Function.iterate_zero_apply,f_entry,drift_entry,entry]
  cases t <;> norm_num [start,move,active,passive,max_def]

theorem split_tail (t : Bool) :
    (cut t).DW (arm t) (middle t)
      (((cut t).f (arm t) 0)^[2] ((cut t).drift (arm t) start move)) < 161/10000 :=
  tail t ((cut t).f_pow_mem (stochastic t) 0
    ((cut t).drift_mem (stochastic t) start_mem move) 2) (split_size t)

end Printed

theorem Proofs.printed : PrintedGoal :=
  ⟨fun t => ⟨Printed.contract t,Printed.priority_lower t,Printed.split_upper t,
    Printed.split_size t,Printed.split_tail t⟩,Printed.diverge⟩

end Whittle
