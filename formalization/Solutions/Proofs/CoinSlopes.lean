/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinDifference

/-! # Lipschitz contraction and preservation of discrete convexity across the quota -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Variance Trials
namespace Support.Coins
variable {b : Budget} {n k : ℕ} {f : ℕ → ℝ} {L : ℝ}

def Slope (b : Budget) (L : ℝ) (f : ℕ → ℝ) :=
  ∀ n < b.N, |f (n+1) - f n| ≤ L

def Curved (b : Budget) (f : ℕ → ℝ) :=
  ∀ n, n+2 ≤ b.N → f (n+1) - f n ≤ f (n+2) - f (n+1)

theorem d_pos : 0 < d1 := by norm_num [d1]
theorem d_lt : d1 < 1 := by norm_num [d1]
theorem lip_pos : 0 < lip := by norm_num [lip,d1]
theorem lip_eq : (1:ℝ) + d1*lip = lip := by norm_num [lip,d1]
theorem small : d1*lip < 1 := by norm_num [lip,d1]

theorem Slope.from_zero (hf : Slope b L f) (hn : n ≤ b.N) :
    |f n - f 0| ≤ n * L := by
  rw [← sum_range_sub f]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range n) (fun j hj => hf j ((mem_range.mp hj).trans_le hn))

theorem Slope.step (hf : Slope b L f) (hL : 0 ≤ L) : Slope b (d1*L) (QN b f) := by
  intro j hj
  rcases le_or_gt b.K j with hk|hk
  · rw [QN_bin (hk.trans (Nat.le_succ _)) hj,QN_bin hk hj.le,sub_self,abs_zero]
    exact mul_nonneg d_pos.le hL
  let h := b.K-(j+1)
  have hh : h < b.K := by unfold h; omega
  have he := QN_difference hh f
  rw [show b.K-h-1 = j by unfold h; omega,
    show b.K-h = j+1 by unfold h; omega] at he
  rw [abs_sub_comm,he,abs_mul,abs_of_pos d_pos]
  apply mul_le_mul_of_nonneg_left _ d_pos.le
  apply abs_le.mpr
  have H : avg (residual b h) (fun i => f (i+1)-f i) 0 ∈ Set.Icc (-L) L := by
    apply residual_bound hh
    intro i hi
    simp only [zero_add]
    have := b.N_pos
    exact abs_le.mp (hf i (by omega))
  exact H

theorem Slope.iterate (hf : Slope b L f) (hL : 0 ≤ L) (k : ℕ) :
    Slope b (d1^k*L) ((QN b)^[k] f) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,Function.iterate_zero_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.step (mul_nonneg (pow_nonneg d_pos.le _) hL)

theorem slope_g (b : Budget) : Slope b 1 (gN b) := by
  intro j _
  rcases le_or_gt b.K j with hk|hk
  · rw [gN,gN,show j+1-b.K = j-b.K+1 by omega,Nat.cast_succ]
    norm_num
  · simp [gN,Nat.sub_eq_zero_of_le hk,Nat.sub_eq_zero_of_le hk.le]

theorem Slope.bell (hf : Slope b lip f) : Slope b lip (gN b + QN b f) := by
  intro j hj
  simp only [Pi.add_apply]
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (slope_g b j hj)
    (hf.step lip_pos.le j hj)).trans_eq lip_eq)

theorem Curved.extended (hf : Curved b f) :
    Monotone (fun i => f (min i (b.N-1)+1) - f (min i (b.N-1))) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases le_or_gt (b.N-1) i with hi|hi
  · rw [min_eq_right hi,min_eq_right (hi.trans (Nat.le_succ i))]
  · rw [min_eq_left hi.le,min_eq_left (by omega : i+1 ≤ b.N-1)]
    exact hf i (by omega)

theorem Curved.low (hf : Curved b f) (hk : n+2 ≤ b.K) :
    QN b f (n+1) - QN b f n ≤ QN b f (n+2) - QN b f (n+1) := by
  let h := b.K-(n+2)
  have hh : h+1 < b.K := by unfold h; omega
  have H (k : ℕ) (hK : k < b.K) : QN b f (b.K-k-1) - QN b f (b.K-k) =
      d1 * avg (residual b k) (fun i => f (min i (b.N-1)+1)-f (min i (b.N-1))) 0 := by
    rw [QN_difference hK]
    apply congrArg
    apply Bounded.congr (residual_bound hK)
    intro i hi
    rw [min_eq_left hi]
  have ht := mul_le_mul_of_nonneg_left (residual_order hh hf.extended) d_pos.le
  rw [← H h (by omega),← H _ hh,show b.K-(h+1)-1 = n by unfold h; omega,
    show b.K-(h+1) = n+1 by unfold h; omega,show b.K-h-1 = n+1 by unfold h; omega,
    show b.K-h = n+2 by unfold h; omega] at ht
  linarith

theorem Curved.bell (hf : Curved b f) (hl : Slope b lip f) : Curved b (gN b + QN b f) := by
  intro i hi
  simp only [Pi.add_apply,gN]
  rcases le_or_gt (i+2) b.K with hk|hk
  · simp only [Nat.sub_eq_zero_of_le hk,Nat.sub_eq_zero_of_le (by omega : i+1 ≤ b.K),
      Nat.sub_eq_zero_of_le (by omega : i ≤ b.K),Nat.cast_zero,zero_add]
    exact hf.low hk
  rw [QN_bin (n := i+2) hk.le hi,QN_bin (show b.K ≤ i+1 by omega) (by omega)]
  rcases le_or_gt b.K i with he|he
  · rw [QN_bin he (by omega),show i+2-b.K = i-b.K+2 by omega,
      show i+1-b.K = i-b.K+1 by omega]
    push_cast
    linarith
  · have H := (abs_le.mp (hl.step lip_pos.le i (by omega))).2
    rw [QN_bin (show b.K ≤ i+1 by omega) (by omega)] at H
    rw [show i+2-b.K = 1 by omega,show i+1-b.K = 0 by omega,show i-b.K = 0 by omega]
    push_cast
    linarith [small]

end Support.Coins
end Whittle
