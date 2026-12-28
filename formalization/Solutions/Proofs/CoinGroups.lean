/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinMixture
public import Solutions.Proofs.VarianceRows

/-! # High, increased and unmodified trials with a specified number of type C in each group -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Polynomial Variance
namespace Support.Coins
open Trials

def types (p q : ℝ) (m c : ℕ) : ℝ[X] := Trials.coin p ^ c * Trials.coin q ^ (m-c)

/-- n high, h increased, M unmodified lows. The respective numbers of type C
among the last two groups are r and w. -/
def groups (n h M r w : ℕ) : ℝ[X] := Trials.coin cut.q ^ n *
  types (pC+d1) (pB+d1) h r * types pC pB M w

def firstC (n h M c : ℕ) := groups n h M (min c h) (c-h)

variable {n h M c r w : ℕ}

theorem types_bound {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hc : c ≤ M) : Bounded M (types p q M c) := by
  have H : Bounded (c+(M-c)) (types p q M c) := by
    apply Bounded.mul
    · apply pow_bound; exact hp
    · apply pow_bound; exact hq
  rwa [Nat.add_sub_of_le hc] at H

theorem groups_bound (n : ℕ) (hr : r ≤ h) (hw : w ≤ M) :
    Bounded (n+h+M) (groups n h M r w) := by
  unfold groups
  apply Bounded.mul
  · apply Bounded.mul
    · apply pow_bound; norm_num [cut]
    · apply types_bound <;> norm_num [pC,pB,d1,hr]
  · apply types_bound <;> norm_num [pC,pB,hw]

theorem first_bound (n : ℕ) (hc : c ≤ h+M) : Bounded (n+h+M) (firstC n h M c) := by
  unfold firstC
  apply groups_bound
  · exact min_le_right ..
  · omega

theorem addH (n h M r w : ℕ) :
    groups (n+1) h M r w = Trials.coin cut.q * groups n h M r w := by
  unfold groups
  rw [pow_succ]
  ring

theorem addC (n h M r w : ℕ) :
    groups n h (M+1) r (w+1) = Trials.coin pC * groups n h M r w := by
  unfold groups types
  rw [Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

theorem addB (n h r : ℕ) (hw : w ≤ M) :
    groups n h (M+1) r w = Trials.coin pB * groups n h M r w := by
  unfold groups types
  rw [show M+1-w = M-w+1 by omega,pow_succ]
  ring

theorem boostC (n h M r w : ℕ) :
    groups n (h+1) M (r+1) w = Trials.coin (pC+d1) * groups n h M r w := by
  unfold groups types
  rw [Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

theorem boostB (n M w : ℕ) (hr : r ≤ h) :
    groups n (h+1) M r w = Trials.coin (pB+d1) * groups n h M r w := by
  unfold groups types
  rw [show h+1-r = h-r+1 by omega,pow_succ]
  ring

theorem tau_mem : tau ∈ Set.Icc (0:ℝ) 1 := by norm_num [tau]
theorem marginal : tau * pC + (1-tau)*pB = cut.q := by norm_num [pC,pB,tau,cut]

theorem avg_high (P : ℝ[X]) (f : ℕ → ℝ) :
    avg (Trials.coin cut.q * P) f 0 =
      tau * avg (Trials.coin pC * P) f 0 + (1-tau) * avg (Trials.coin pB * P) f 0 := by
  rw [mix_change,marginal]

end Support.Coins
end Whittle
