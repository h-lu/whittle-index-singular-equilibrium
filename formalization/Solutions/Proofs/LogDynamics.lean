/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogIndex
public import Solutions.Proofs.StrictCut
public import Solutions.Proofs.PriorityPieces

/-! # Exact group coordinates, hidden-split correction and the fixed point -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic
namespace LogArm

theorem p_simplex : simplex cut.p := by
  constructor
  · intro i; fin_cases i <;> norm_num [cut]
  · norm_num [mass,cut,Fin.sum_univ_four]

theorem m0 (m : V 4) :
    Arm.allocation cut.q m 0 = min (m 0) cut.q := by
  rw [Arm.allocation, ← before,before_first m (i := 0) rfl,sub_zero,max_eq_left q_pos.le]

theorem m1 (m : V 4) : Arm.allocation cut.q m 1 = middle m := by
  rw [Arm.allocation,← before,before_adj m (i := 0) (j := 1) rfl,through_eq,
    before_first m rfl,zero_add,min_comm]
  rfl

def map (m : V 4) := arm.fluid cut.q m

theorem map_coord (m : V 4) (j : State 4) :
    map m j = (∑ i, m i * passive i j) +
      middle m * (arm.P true 1 j - passive 1 j) := by
  rw [map,Arm.fluid_apply]
  have he (i : State 4) : ∑ a, priorityMass cut.q m i a * arm.P a i j =
      m i * passive i j + (if i = 1 then middle m * (arm.P true 1 j - passive 1 j) else 0) := by
    rw [Fintype.sum_bool,priority_true,priority_false,passive_row]
    by_cases hi : i = 1
    · subst i; rw [m1,ite_eq_left rfl]; ring
    · rw [unchanged hi,ite_eq_right hi]; ring
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

theorem map_disc (m : V 4) : discrepancy (map m) = 0 := by
  simp only [discrepancy,map_coord]
  norm_num [Fin.sum_univ_four,arm,passive,split]
  ring

theorem map_xy (m : V 4) (hm : simplex m) :
    xy (map m) = predictor m + discrepancy m • vec ![-29/42,-17/21] := by
  have he := hm.2
  rw [mass,Fin.sum_univ_four] at he
  ext j
  fin_cases j <;> norm_num [predictor,xy,shortage,q_eq,discrepancy,map_coord,
    Fin.sum_univ_four,arm,passive,split,PiLp.smul_apply] <;> linarith

theorem xy_injective {m n : V 4} (hm : simplex m) (hn : simplex n)
    (hd : discrepancy m = discrepancy n) (h : xy m = xy n) : m = n := by
  have hx := congrArg (fun x : V 2 => x 0) h
  have hy := congrArg (fun x : V 2 => x 1) h
  have hs := hm.2.trans hn.2.symm
  norm_num [xy,shortage,mass,Fin.sum_univ_four,discrepancy] at hx hy hd hs
  ext i
  fin_cases i <;> norm_num <;> linarith

theorem map_simplex {m} (hm : simplex m) : simplex (map m) :=
  Arm.fluid_simplex stochastic _ hm

theorem fixed : arm.Fixed cut.q cut.p := by
  refine ⟨q_pos,q_lt,p_simplex,xy_injective (m := map cut.p) (map_simplex p_simplex) p_simplex ?_ ?_⟩
  · rw [map_disc]
    norm_num [discrepancy,cut]
  · rw [map_xy _ p_simplex]
    ext i
    fin_cases i <;> norm_num [predictor,xy,shortage,middle,discrepancy,cut,PiLp.smul_apply]

theorem singular : cut.Singular arm := by
  refine ⟨fixed,rfl,?_⟩
  change through cut.p 0 = cut.q
  rw [through_eq, before_first _ rfl,zero_add]
  rfl

theorem relaxed : arm.relaxed cut.q = cut.q := by
  rw [← fixed.reward standard,← priority_payoff]
  simp only [Arm.payoffLP,singular.occupation]
  norm_num [Fin.sum_univ_four,Fintype.sum_bool,cut,Cut.high,arm]

theorem strict : cut.Strict arm (1/2) := by
  have hn : (1/2 : ℝ) ∈ Set.Ioo (arm.index cut.ell) (arm.index cut.j) := by
    norm_num [indices,prices,cut]
  refine (Cut.strict_iff standard hn).mpr ?_
  intro f hf
  funext i
  have h := hf.action i
  cases hfi : f i <;> rw [hfi] at h
  · rw [passive_iff] at h
    fin_cases i <;> norm_num [prices,natReal,cut,Cut.high] at *
  · rw [active_iff] at h
    fin_cases i <;> norm_num [prices,natReal,cut,Cut.high] at *

end LogArm
end Whittle
