/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogJordan

/-! # A bounded potential summing all three phases of a deterministic excursion -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support.Logarithmic
namespace LogArm
variable {m : V 4}

/-- The offsets account for at most two changes of sign of the shortage.
Within the nonnegative phase, subtracting three times the second
recursion from four times the first leaves a decrement of x - 3u/4. -/
def energy (x y : ℝ) : ℝ :=
  if x < 0 then (if y < 0 then 400 else 0) + 16*(|x|+|y|)
  else 200 + 16*(4*x-3*y) + 4*|y|

theorem xy_bounds (hm : simplex m) : |xy m 0| ≤ 1 ∧ |xy m 1| ≤ 1 := by
  have hs := hm.2
  rw [mass,Fin.sum_univ_four] at hs
  rw [xy_zero,shortage,xy_one,q_eq,abs_le,abs_le]
  have h := hm.1
  constructor <;> constructor <;> linarith [h 0,h 1,h 2,h 3]

theorem energy_bounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ energy x y ∧ energy x y ≤ 500 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  unfold energy
  split_ifs <;> constructor <;>
    linarith [(abs_le.mp hx).2,abs_nonneg x,abs_nonneg y]

theorem energy_decrease {x y X Y u : ℝ} (hy : |y| ≤ 1)
    (hx' : |X| ≤ 1) (hy' : |Y| ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ max x 0)
    (hX : X = 3/4*x - 3/16*y + 3/4*u) (hY : Y = 3/4*y + 3/4*u) :
    |x|+|y| ≤ energy x y - energy X Y := by
  have h₁ := (abs_le.mp hy).2
  have h₂ := (abs_le.mp hy').1
  have hh := abs_nonneg y
  have hx₀ := abs_nonneg x
  by_cases hn : x < 0
  · rw [max_eq_right hn.le] at hu'
    have he := le_antisymm hu' hu
    rw [energy,ite_eq_left hn]
    by_cases hm : X < 0
    · have ht : |X| ≤ 3/4*|x| + 3/16*|y| := by
        rw [hX,he,mul_zero,add_zero]
        simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/16)] using abs_sub (3/4*x) (3/16*y)
      have hv : |Y| = 3/4*|y| := by
        rw [hY,he,mul_zero,add_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
      rw [energy,ite_eq_left hm]
      split_ifs <;> linarith
    · have hneg : y < 0 := by linarith
      rw [energy,ite_eq_right hm,ite_eq_left hneg]
      linarith [(abs_le.mp hx').2]
  · rw [max_eq_left (le_of_not_gt hn)] at hu'
    rw [energy,ite_eq_right hn,energy,abs_of_nonneg (le_of_not_gt hn)]
    by_cases hm : X < 0
    · have hp : 0 ≤ Y := by linarith
      rw [ite_eq_left hm,ite_eq_right hp.not_gt]
      linarith
    · have ht : |Y| ≤ 3/4*|y| + 3/4*u := by
        rw [hY]
        simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4),abs_of_nonneg hu]
          using abs_add_le (3/4*y) (3/4*u)
      rw [ite_eq_right hm]
      linarith

def potential (m : V 4) := energy (xy m 0) (xy m 1)

theorem potential_bounds (hm : simplex m) : 0 ≤ potential m ∧ potential m ≤ 500 :=
  energy_bounds (xy_bounds hm).1 (xy_bounds hm).2

theorem energy_step (hm : simplex m) (hd : discrepancy m = 0) :
    |xy m 0|+|xy m 1| ≤ potential m - potential (map m) := by
  obtain ⟨_,hy⟩ := xy_bounds hm
  obtain ⟨hx',hy'⟩ := xy_bounds (map_simplex hm)
  refine energy_decrease hy hx' hy' (u := middle m)
    (le_min (le_max_right ..) (hm.1 1)) (min_le_left ..) ?_ ?_
  · rw [xy_split hm hd,predictor_zero]
  · rw [xy_split hm hd,predictor_one]

end LogArm
end Whittle
