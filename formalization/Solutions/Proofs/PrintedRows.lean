/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Prefix
public import Solutions.Proofs.Index
public import Solutions.Proofs.PriorityPieces

/-! # The two positive rational calibrations and their cut locations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Printed
variable {t : Bool}

theorem entry (t a : Bool) (i j : State 3) :
    (arm t).P a i j = if a then
      active i j + (if i = 0 then ![if t then (4039579407:ℝ)/15414669800000000 else 0,0,
        -(if t then (4039579407:ℝ)/15414669800000000 else 0)] j else 0)
      else passive i j := by
  cases a
  · rfl
  simp only [arm,ite_true,Matrix.add_apply,Matrix.of_apply]
  split <;> rfl

theorem rational_div (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ r : ℚ, (OfNat.ofNat m : ℝ) / OfNat.ofNat n = r :=
  ⟨(OfNat.ofNat m : ℚ)/OfNat.ofNat n,by rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]⟩

set_option maxHeartbeats 1200000 in
theorem rational (t : Bool) : (arm t).PositiveRational := by
  intro a i j
  rw [entry]
  cases t <;> cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [active,passive] <;> exact rational_div _ _

theorem stochastic (t : Bool) : (arm t).Stochastic := by
  refine ⟨by decide,fun i a => ⟨fun j => (rational t a i j).1.le,?_⟩⟩
  simp only [mass,Fin.sum_univ_three,Arm.row_apply,entry]
  cases t <;> cases a <;> fin_cases i <;> norm_num [active,passive]

theorem recurrent (t : Bool) : (arm t).Recurrent := by
  intro f
  refine ⟨1,one_pos,fun i j => ?_⟩
  rw [pow_one]
  exact (rational t (f i) i j).1

theorem cut_j (t : Bool) : (cut t).j = 0 := by cases t <;> rfl
theorem cut_ell (t : Bool) : (cut t).ell = 1 := by cases t <;> rfl
theorem cut_level (t : Bool) : (cut t).p 0 = (cut t).q := by cases t <;> rfl

theorem price_order (t : Bool) : prices t 2 < prices t 1 ∧ prices t 1 < prices t 0 := by
  cases t <;> norm_num [prices]

theorem cut_below : (cut false).q < 2/5 := by norm_num [cut]

end Printed
end Whittle
