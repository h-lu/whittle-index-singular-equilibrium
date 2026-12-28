/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridPartition

/-! # Summable weights for all lattice shifts and their first differences -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice.Grid
variable {k : ℕ} {t : ℝ} {x y : V k}

def wt (x : V k) := ((1+‖x‖)^(k+1))⁻¹

theorem wt_pos (x : V k) : 0 < wt x := by unfold wt; positivity

theorem wt_int (k : ℕ) : Integrable (wt : V k → ℝ) := by
  have hh := integrable_one_add_norm (E := V k) (μ := volume) (r := ↑(k+1:ℕ))
    (by rw [finrank_euclideanSpace_fin]; norm_cast; omega)
  refine hh.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,wt]

theorem scale_le {r : ℝ} (hr : 0 ≤ r) (h : ‖x-y‖ ≤ r) :
    1+‖x‖ ≤ (1+r)*(1+‖y‖) := by
  linarith [norm_sub_norm_le x y,mul_nonneg hr (norm_nonneg y)]

def slope (k : ℕ) := ((k:ℝ)+1)*(1+k)^k

theorem slope_pos (k : ℕ) : 0 < slope k := by unfold slope; positivity

theorem wt_move (h : ‖x-y‖ ≤ k) :
    |wt y-wt x| ≤ wt x * (slope k * ‖x-y‖) := by
  let q := (1+‖x‖)/(1+‖y‖)
  have he : wt y - wt x = wt x * (q^(k+1) - 1^(k+1)) := by
    unfold q wt
    rw [div_pow,mul_sub,one_pow,mul_one,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (by positivity),
      one_mul]
  have hq : |q| ≤ (1+k:ℝ) := by
    rw [abs_of_nonneg (by unfold q; positivity : 0 ≤ q)]
    exact (div_le_iff₀ (by positivity)).mpr (scale_le (by positivity) h)
  have ha : |q-1| ≤ ‖x-y‖ := by
    unfold q
    rw [div_sub_one (by positivity),add_sub_add_left_eq_sub,abs_div,
      abs_of_pos (by positivity : 0 < 1+‖y‖)]
    exact (div_le_self (abs_nonneg _) (by simp)).trans (abs_norm_sub_norm_le _ _)
  rw [he,abs_mul,abs_of_pos (wt_pos _)]
  refine mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le _ _ _).trans ?_) (wt_pos _).le
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,slope,mul_comm _ ‖x-y‖,← mul_assoc]
  gcongr
  exact max_le hq (by simp)

def integralBound (k : ℕ) := 1+(1+(k:ℝ))^(k+1)*(∫ x : V k, wt x)

theorem integralBound_pos (k : ℕ) : 0 < integralBound k := by
  have : 0 ≤ ∫ x : V k, wt x := integral_nonneg fun _ => (wt_pos _).le
  unfold integralBound
  positivity

theorem wt_tile (ht : 0 < t) (hu : t ≤ 1) (x : V k) :
    t^k * wt x ≤ (1+(k:ℝ))^(k+1) * tile t wt x := by
  have := cell_finite (0 : V k) t
  have hm := (wt_int k).comp_add_left x
  rw [tile,← integral_const_mul,← cell_real (0 : V k) ht,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _) (hm.const_mul _).integrableOn
    (cell_meas _ _) fun y hy => ?_
  have hh : ‖x+y-x‖ ≤ k := by
    rw [add_sub_cancel_left]
    exact (cell_norm hy).trans (mul_le_of_le_one_right (by positivity) hu)
  unfold wt
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (scale_le (by positivity) hh) _

end Support.Lattice.Grid
end Whittle
