/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PhaseMoments

/-! # Uniform fourth-order log expansion and exact homogeneity of the cumulants -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Fourier
variable {d : ℕ} {p : V d} {z w : ℂ} {r : ℝ}

theorem cum2_bound (hp : simplex p) (u : V d) : ‖cum2 p u‖ ≤ (2*‖u‖)^2 := by
  rw [cum2,norm_div,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (raw_bound hp u 2)

theorem cum3_bound (hp : simplex p) (u : V d) : ‖cum3 p u‖ ≤ (2*‖u‖)^3 := by
  rw [cum3,norm_div,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (raw_bound hp u 3)

theorem cum4_bound (hp : simplex p) (u : V d) : ‖cum4 p u‖ ≤ 2*(2*‖u‖)^4 := by
  rw [cum4,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,Complex.norm_ofNat]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans (raw_bound hp u 4)
  rw [norm_div,Complex.norm_ofNat,norm_pow]
  refine (div_le_self (by positivity) (by norm_num)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (cum2_bound hp u) 2).trans_eq ?_)
  ring

theorem log_small (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z) - (z - z^2/2)‖ ≤ ‖z‖^3 := by
  have hl : Complex.logTaylor (2+1) z = z - z^2/2 := by
    norm_num [Complex.logTaylor,sum_range_succ]
    ring
  rw [← hl]
  refine (Complex.norm_log_sub_logTaylor_le 2 (by linarith : ‖z‖ < 1)).trans ?_
  norm_num
  rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg z) 3),
    pow_nonneg (norm_nonneg z) 3]

theorem corrected_log {v : ℂ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hz : ‖z‖ ≤ r^2)
    (hw : ‖w‖ ≤ r^2) (hd : ‖z-w‖ ≤ r^3) (hf : ‖z-v‖ ≤ r^5) :
    ‖Complex.log (1+z) - (v-w^2/2)‖ ≤ 3*r^5 := by
  have he : ‖(z^2-w^2)/2‖ ≤ r^5 := by
    rw [norm_div,Complex.norm_ofNat,sq_sub_sq,norm_mul]
    have hs := (norm_add_le z w).trans (add_le_add hz hw)
    rw [div_le_iff₀ (by norm_num)]
    exact (mul_le_mul hs hd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht : ‖Complex.log (1+z) - (z-z^2/2)‖ ≤ r^5 := by
    refine (log_small (hz.trans (by nlinarith))).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hz 3).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr (by linarith) (by decide)
  have hh : Complex.log (1+z) - (v-w^2/2) =
      (Complex.log (1+z) - (z-z^2/2)) + (z-v) - (z^2-w^2)/2 := by ring
  rw [hh]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ht hf)) he).trans_eq
    (by ring))

theorem single_log (hp : simplex p) (u : V d) (hu : 2*‖u‖ ≤ 1/2) :
    single p u ≠ 0 ∧
      ‖Complex.log (single p u) - (cum2 p u + cum3 p u + cum4 p u)‖ ≤ 3*(2*‖u‖)^5 := by
  have h₂ := single_taylor hp u (by linarith) 2 le_rfl
  have h₃ := single_taylor hp u (by linarith) 3 (by decide)
  have h₅ := single_taylor hp u (by linarith) 5 (by decide)
  norm_num [sum_range_succ,raw_zero hp,raw_one hp,Nat.factorial] at h₂ h₃ h₅
  constructor
  · intro he
    rw [he,zero_sub,norm_neg,norm_one] at h₂
    nlinarith [norm_nonneg u]
  have ht := corrected_log (w := cum2 p u)
    (v := cum2 p u + cum3 p u + raw 4 p u / 24) (by positivity) hu h₂ (cum2_bound hp u)
    (by rw [sub_sub]; exact h₃)
    (by rw [sub_sub,← add_assoc,← add_assoc]; exact h₅)
  rw [add_sub_cancel,sub_eq_add_neg] at ht
  unfold cum4
  convert ht using 3
  ring

theorem cum2_smul (p u : V d) (t : ℝ) : cum2 p (t • u) = (t:ℂ)^2 * cum2 p u := by
  rw [cum2,raw_smul,cum2,mul_div_assoc]

theorem cum3_smul (p u : V d) (t : ℝ) : cum3 p (t • u) = (t:ℂ)^3 * cum3 p u := by
  rw [cum3,raw_smul,cum3,mul_div_assoc]

theorem cum4_smul (p u : V d) (t : ℝ) : cum4 p (t • u) = (t:ℂ)^4 * cum4 p u := by
  rw [cum4,raw_smul,cum2_smul,cum4]
  ring

end Fourier
end Whittle
