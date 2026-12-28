/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AuxiliaryBias

/-! # Transferring an increase from type B to type C lowers the next convex bias -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Polynomial Variance
namespace Support.Coins
variable {n h M r w : ℕ} {b : Budget} {f : ℕ → ℝ}

theorem Curved.exchange (hf : Curved b f) {P : ℝ[X]} {k : ℕ}
    (hP : Bounded k P) (hk : k+2 ≤ b.N) :
    avg (Trials.coin (pC+d1) * (Trials.coin pB * P)) f 0 ≤
      avg (Trials.coin (pB+d1) * (Trials.coin pC * P)) f 0 := by
  have he : avg P (fun i => f (i+1)-f i) 0 ≤ avg P (fun i => f (i+2)-f (i+1)) 0 :=
    hP.mono fun i hi => hf i (by omega)
  rw [avg_sub,avg_sub,avg_next,
    show avg P (fun i => f (i+2)) 0 = avg P f 2 from
      (avg_next P (fun i => f (i+1)) 0).trans (avg_next P f 1)] at he
  have hp : 0 ≤ d1 * (pC-pB) := by norm_num [d1,pC,pB]
  simp only [avg_coin_mul,zero_add]
  linarith only [mul_le_mul_of_nonneg_left he hp]

theorem Curved.prefer (hf : Curved b f) (ht : n+h+M = b.N) (hr : r < h) (hw : w+1 ≤ M) :
    avg (groups n h M (r+1) w) f 0 ≤ avg (groups n h M r (w+1)) f 0 := by
  cases h with
  | zero => omega
  | succ h =>
    cases M with
    | zero => omega
    | succ M =>
      have hr' := Nat.le_of_lt_succ hr
      have hw' := Nat.le_of_succ_le_succ hw
      rw [boostC,addB n h r hw',boostB n _ _ hr',addC]
      exact hf.exchange (groups_bound n hr' hw') (by omega)

theorem Curved.optimal (hf : Curved b f) (ht : n+h+M = b.N) (hr : r ≤ h) (hw : w ≤ M) :
    avg (firstC n h M (r+w)) f 0 ≤ avg (groups n h M r w) f 0 := by
  induction w generalizing r with
  | zero =>
    rw [firstC,Nat.add_zero,min_eq_left hr,Nat.sub_eq_zero_of_le hr]
  | succ w ih =>
    rcases hr.eq_or_lt with he|he
    · subst r
      rw [firstC,min_eq_right (Nat.le_add_right h _),Nat.add_sub_cancel_left]
    · refine le_trans ?_ (hf.prefer ht he hw)
      rw [show r+(w+1) = r+1+w by omega]
      exact ih he (by omega)

theorem Curved.allocate (hf : Curved b f) (ht : n+h+M = b.N) (hr : r ≤ h)
    (hw : w ≤ M) {c : ℕ} (hc : c = r+w) :
    avg (firstC n h M c) f 0 ≤ avg (groups n h M r w) f 0 := by
  rw [hc]
  exact hf.optimal ht hr hw

end Support.Coins
end Whittle
