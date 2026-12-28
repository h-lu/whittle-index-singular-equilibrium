/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Coins
public import Solutions.Proofs.Index
public import Solutions.Proofs.ConditionalSplit

/-! # The positive four-state chain, conditional type C probability and exact high-count rows -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem entry (a : Bool) (i j : State 4) :
    arm.P a i j = (1/100) * (if a then active else passive) i j := rfl

theorem rational_frac (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ r : ℚ, (OfNat.ofNat m : ℝ) / OfNat.ofNat n = r :=
  ⟨(OfNat.ofNat m : ℚ)/OfNat.ofNat n,by rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]⟩

theorem rational_inv (n : ℕ) [n.AtLeastTwo] : ∃ r : ℚ, (1:ℝ) / OfNat.ofNat n = r :=
  ⟨(1:ℚ)/OfNat.ofNat n,by rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]⟩

theorem rational : arm.PositiveRational := by
  intro a i j
  cases a <;> fin_cases i <;> fin_cases j <;> norm_num [entry,active,passive] <;>
    first | exact rational_frac _ _ | exact rational_inv _

theorem stochastic : arm.Stochastic := by
  refine ⟨by decide,fun i a => ⟨fun j => (rational a i j).1.le,?_⟩⟩
  simp only [mass,Fin.sum_univ_four,Arm.row_apply,entry]
  cases a <;> fin_cases i <;> norm_num [active,passive]

theorem recurrent : arm.Recurrent := by
  intro f
  refine ⟨1,one_pos,fun i j => ?_⟩
  rw [pow_one]
  exact (rational (f i) i j).1

theorem split_row (a : Bool) (i : State 4) : arm.P a i 3 = tau * (1 - arm.P a i 0) := by
  cases a <;> fin_cases i <;> norm_num [entry,active,passive,tau]

theorem split : splitGivenHigh arm 0 3 tau :=
  Proofs.conditionalSplit 4 arm stochastic 0 3 (by decide) tau (by norm_num [tau]) split_row

theorem c_lower (a : Bool) (i : State 4) : 11/100 ≤ arm.P a i 3 := by
  cases a <;> fin_cases i <;> norm_num [entry,active,passive]

theorem p_high (a : Bool) (i : State 4) :
    arm.P a i 0 = eta i + if a ∧ (i = 1 ∨ i = 3) then d1 else 0 := by
  cases a <;> fin_cases i <;> norm_num [entry,active,passive,eta,d1,pB,pC,cut]

theorem eta_row (a : Bool) (i : State 4) : dot (arm.row i a) eta = cut.q := by
  simp only [dot,Fin.sum_univ_four,Arm.row_apply,entry]
  cases a <;> fin_cases i <;> norm_num [active,passive,eta,pB,pC,cut]

theorem factor : d1 * (pC - pB) = ratio 1 80 := by norm_num [d1,pC,pB,ratio,natReal]

end Variance
end Whittle
