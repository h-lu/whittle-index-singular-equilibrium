/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogLower

/-! # A strict total variation contraction for the passive transition -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic Concentration
namespace LogArm
variable {b : Budget}

def distance (v : V 4) := ∑ i, |v i - cut.p i|

theorem norm_distance (v : V 4) : ‖v - cut.p‖ ≤ distance v := norm_le_l1 _

theorem distance_change (v w : V 4) :
    distance v ≤ distance w + 4 * ‖v - w‖ := by
  have h (i) : |v i - cut.p i| ≤ |w i - cut.p i| + ‖v - w‖ := by
    have ht : |v i - w i| ≤ ‖v - w‖ := abs_coord (v-w) i
    exact (abs_sub_le _ (w i) _).trans (by linarith)
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  simp [sum_add_distrib,distance,State]

theorem distance_two {v : V 4} (h : simplex v) : distance v ≤ 2 := by
  have hp := p_simplex
  have hh (i) : |v i - cut.p i| ≤ v i + cut.p i := by
    simpa [abs_of_nonneg (h.1 i),abs_of_nonneg (hp.1 i)] using abs_sub (v i) (cut.p i)
  refine (sum_le_sum fun i _ => hh i).trans_eq ?_
  rw [sum_add_distrib,← mass.eq_def,← mass.eq_def,h.2,hp.2]
  norm_num

theorem passive_fixed (j : State 4) : ∑ i, cut.p i * passive i j = cut.p j := by
  have h : map cut.p = cut.p := fixed.2.2.2
  have ht := map_coord cut.p j
  have h₀ : middle cut.p = 0 := by norm_num [middle,shortage,cut]
  rw [h,h₀,zero_mul,add_zero] at ht
  exact ht.symm

theorem passive_drift {m p : V 4} (hm : simplex m)
    (hp : ∀ j, p j = ∑ i, m i * passive i j) :
    distance p ≤ distance m * (1 - 4 * ε) := by
  have h (j) : p j - cut.p j = ∑ i, (m i - cut.p i) * (passive i j - ε) := by
    have h₁ : ∑ i, m i = 1 := hm.2
    have h₂ : ∑ i, cut.p i = 1 := p_simplex.2
    rw [hp]
    simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,h₁,h₂,passive_fixed]
    ring
  have hh (i j) : ε ≤ passive i j := row_min false _ _
  simp only [distance,h]
  refine (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hh _ _))]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have ht : ∑ j, passive i j = 1 := stochastic.total false i
  rw [← mul_sum,sum_sub_distrib,ht]
  simp [State]

theorem passive_center (x : Pop 4 b) (a : Move b) (ha : activeCounts x a 1 = 0)
    (j : State 4) : center arm x a j = ∑ i, comp x i * passive i j := by
  have h := move_feasible x a
  have he := fraction_successor stochastic (z := executed x a) h j
  rw [countNext_eq] at he
  rw [center,vsum_apply]
  simp only [PiLp.smul_apply,smul_eq_mul]
  rw [he]
  apply sum_congr rfl
  intro i _
  have hh : ∑ u, fraction b (executed x a) i u = comp x i :=
    fraction_mass (z := executed x a) h i
  rw [← hh,sum_mul]
  apply sum_congr rfl
  intro u _
  by_cases hi : i = 1
  · subst i
    cases u
    · rfl
    · simp [fraction,executed,groupSize,ha]
  rw [unchanged hi]

end LogArm
end Whittle
