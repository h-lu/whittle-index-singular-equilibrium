/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RemovedCoin

/-! # Stochastic comparison after replacing one remaining high trial with a fresh type -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Polynomial Variance
namespace Support.Coins
variable {n c j h M : ℕ} {f g : ℕ → ℝ}

theorem coin_order {P : ℝ[X]} (hP : Bounded M P) (hf : ∀ i ≤ M, f i ≤ f (i+1))
    {p q : ℝ} (hp : p ≤ q) :
    avg (Trials.coin p * P) f 0 ≤ avg (Trials.coin q * P) f 0 := by
  rw [← sub_nonneg,change]
  apply mul_nonneg (sub_nonneg.mpr hp)
  rw [← avg_next]
  exact sub_nonneg.mpr (hP.mono hf)

theorem mix_order {a b c d : ℝ} (h : a ≤ c) (h' : b ≤ d) :
    tau*a + (1-tau)*b ≤ tau*c + (1-tau)*d :=
  add_le_add (mul_le_mul_of_nonneg_left h tau_mem.1)
    (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr tau_mem.2))

theorem order_C (n : ℕ) (hc : c ≤ h+M) (hj : j ≤ 1) (hf : Monotone f) :
    avg (Trials.coin pC * removed n h M c j) f 0 ≤ avg (removed n (h+1) M (c+1) j) f 0 := by
  unfold removed
  rw [show min (c+1) (h+1) = min c h + 1 by omega,boostC,
    show c+1+j-(h+1+1) = c+j-(h+1) by omega]
  exact coin_order (groups_bound n (min_le_right c h) (by omega : c+j-(h+1) ≤ M))
    (fun i _ => hf (Nat.le_succ i)) (by norm_num [d1])

theorem order_B (n : ℕ) (hc : c ≤ h+M) (hj : j ≤ 1) (hf : Monotone f) :
    avg (Trials.coin pB * removed n h M c j) f 0 ≤ avg (removed n (h+1) M c j) f 0 := by
  unfold removed
  rcases le_or_gt c h with ht|ht
  · rw [min_eq_left ht,min_eq_left (by omega : c ≤ h+1),
      Nat.sub_eq_zero_of_le (by omega : c+j ≤ h+1),
      Nat.sub_eq_zero_of_le (by omega : c+j ≤ h+1+1),boostB n M 0 ht]
    exact coin_order (groups_bound n ht (Nat.zero_le M)) (fun i _ => hf (Nat.le_succ i))
      (by norm_num [d1])
  · rw [min_eq_right ht.le,min_eq_right (by omega : h+1 ≤ c),boostC]
    have H : Bounded (n+h+M) (groups n h M h (c+j-(h+1+1))) :=
      groups_bound n (le_refl h) (by omega : c+j-(h+1+1) ≤ M)
    by_cases hv : c+j ≤ h+1
    · rw [show c+j-(h+1) = c+j-(h+1+1) by omega]
      exact coin_order H (fun i _ => hf (Nat.le_succ i)) (by norm_num [pB,pC,d1])
    · rw [← addB n h h (by omega : c+j-(h+1) ≤ M),
        show c+j-(h+1) = c+j-(h+1+1)+1 by omega,addC]
      exact coin_order H (fun i _ => hf (Nat.le_succ i)) (by norm_num [d1])

theorem order_one (n : ℕ) (hc : c ≤ h+M) (hj : j ≤ 1) (hf : Monotone f) :
    avg (removed (n+1) h M c j) f 0 ≤
      tau * avg (removed n (h+1) M (c+1) j) f 0 +
      (1-tau) * avg (removed n (h+1) M c j) f 0 := by
  rw [show removed (n+1) h M c j = Trials.coin cut.q * removed n h M c j from addH ..,
    avg_high]
  exact mix_order (order_C n hc hj hf) (order_B n hc hj hf)

theorem order_two (n : ℕ) (hc : c ≤ h+M) (hf : Monotone f) :
    avg (excluded (n+1) h M c) f 0 ≤
      tau * avg (excluded n (h+1) M (c+1)) f 0 + (1-tau) * avg (excluded n (h+1) M c) f 0 := by
  simp only [excluded,avg_mix]
  exact (mix_order (order_one n hc le_rfl hf) (order_one n hc (Nat.zero_le _) hf)).trans_eq
    (by ring)

theorem residual_order {b : Budget} (hh : h+1 < b.K) (hf : Monotone f) :
    avg (residual b h) f 0 ≤ avg (residual b (h+1)) f 0 := by
  rw [residual,residual,avg_randomize,avg_randomize,
    show h+1+(b.N-b.K) = h+(b.N-b.K)+1 by omega,bin_succ]
  apply bin_mono tau_mem
  intro c hc
  rw [show b.K-h-1 = b.K-(h+1)-1+1 by omega]
  exact order_two _ hc hf

end Support.Coins
end Whittle
