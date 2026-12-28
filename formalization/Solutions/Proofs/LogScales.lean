/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogUnion

/-! # Exponential, square-root and logarithmic scales with uniform constants -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Finset

theorem Budget.exp_le_t (b : Budget) {c : ℝ} (hc : 0 < c) :
    exp (-c * b.N) ≤ (1/c) * b.t := by
  have ht : √b.N ≤ b.N := by nlinarith [b.sqrt_one,sq_sqrt b.N_real.le]
  rw [neg_mul,exp_neg,Budget.t,one_div,← mul_inv,inv_le_inv₀ (exp_pos _) (mul_pos hc b.sqrt_pos)]
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans ((le_add_of_nonneg_right one_pos.le).trans
    (add_one_le_exp _))

namespace LogArm

theorem t_small {A u : ℝ} (hu : 0 < u) :
    ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → A * b.t ≤ u * invLog b := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht : Tendsto (fun n : ℕ => A * (log (n:ℝ) / √n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def,mul_zero] using
      (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hu))
  refine ⟨n,?_⟩
  intro b hb
  rw [invLog,← div_eq_mul_inv,le_div_iff₀ b.log_pos,Budget.t]
  exact (show A * (√b.N)⁻¹ * log b.N = A * (log b.N / √b.N) by ring).trans_le
    (hn b.N hb).le

def span (b : Budget) (L : ℝ) := ⌈log b.N / (2 * log L)⌉₊

theorem span_low (b : Budget) {L : ℝ} (hL : 1 < L) :
    log b.N ≤ (span b L : ℝ) * (2 * log L) :=
  (div_le_iff₀ (mul_pos (by norm_num) (log_pos hL))).mp (Nat.le_ceil _)

theorem span_pow (b : Budget) {L : ℝ} (hL : 1 < L) :
    L^(span b L) ≤ L * √b.N := by
  have hl := log_pos hL
  have hp : 0 < L := by linarith
  rw [← log_le_log_iff (by positivity) (mul_pos hp b.sqrt_pos),log_pow,
    log_mul hp.ne' b.sqrt_pos.ne',log_sqrt b.N_real.le]
  have h : (span b L : ℝ) ≤ log b.N/(2*log L) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg b.log_pos.le (by positivity))).le
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hl)).mp (sub_le_iff_le_add.mpr h)
  linarith

theorem error_sum (b : Budget) {L C : ℝ} (hL : 1 < L) (hC : 0 < C) :
    ∑ k ∈ range (span b L), C * L^k * b.t ≤ C * L / (L-1) := by
  rw [← sum_mul,← mul_sum,geom_sum_eq hL.ne',Budget.t]
  have h := span_pow b hL
  have hl : 0 < L - 1 := sub_pos.mpr hL
  have ht := b.sqrt_pos
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hC.le]

def countBound := clockBound + 2 / log 2

theorem count_pos : 0 < countBound := by
  have := clock_pos
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold countBound
  positivity

theorem count_le (b : Budget) : ((⌈clockBound * log b.N⌉₊ + 1 : ℕ) : ℝ) ≤ countBound * log b.N := by
  have ht := (Nat.ceil_lt_add_one (mul_nonneg clock_pos.le b.log_pos.le)).le
  have hl : 2 ≤ 2 / log 2 * log b.N := by
    have h : 0 < log 2 := log_pos (by norm_num)
    exact le_trans (le_of_eq (div_mul_cancel₀ 2 h.ne').symm)
      (mul_le_mul_of_nonneg_left b.log_two (by positivity))
  unfold countBound
  push_cast
  linarith

end LogArm
end Whittle
