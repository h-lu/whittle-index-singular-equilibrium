/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogPotential
public import Solutions.Proofs.LogChance
public import Solutions.Proofs.StepDistance

/-! # A common logarithmic horizon and bounds on the observed coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Support Support.Logarithmic
namespace LogArm
variable {b : Budget}

def threshold : ℝ := 16000
def duration : ℝ := (log (16/15))⁻¹
def horizon (b : Budget) : ℕ := ⌈duration * log b.N⌉₊

theorem duration_pos : 0 < duration := inv_pos.mpr (log_pos (by norm_num))
theorem threshold_pos : 0 < threshold := by norm_num [threshold]

theorem horizon_bound (b : Budget) : √b.N ≤ (16/15 : ℝ)^(horizon b) := by
  have hl : 0 < log (16/15) := log_pos (by norm_num)
  have hn := b.N_real
  have h : √b.N ≤ b.N := by nlinarith [b.sqrt_one,sq_sqrt hn.le]
  apply h.trans
  rw [← log_le_log_iff hn (by positivity),log_pow,← div_le_iff₀ hl,div_eq_inv_mul]
  exact Nat.le_ceil _

theorem horizon_return (b : Budget) : (15/16 : ℝ)^(horizon b) * √b.N ≤ 1 := by
  rw [show (15/16:ℝ) = (16/15)⁻¹ by norm_num,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  exact horizon_bound b

theorem horizon_growth (b : Budget) : √b.N / (9/8 : ℝ)^(horizon b) ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact (horizon_bound b).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem inf_nonneg (v : V 2) : 0 ≤ infinityNorm v :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem inf_bounds (v : V 2) :
    |v 0| ≤ infinityNorm v ∧ |v 1| ≤ infinityNorm v := ⟨le_max_left ..,le_max_right ..⟩

theorem inf_add (v u : V 2) :
    infinityNorm (v + u) ≤ infinityNorm v + infinityNorm u :=
  max_le ((abs_add_le _ _).trans (add_le_add (inf_bounds v).1 (inf_bounds u).1))
    ((abs_add_le _ _).trans (add_le_add (inf_bounds v).2 (inf_bounds u).2))

theorem inf_norm (v : V 2) : infinityNorm v ≤ ‖v‖ :=
  max_le (abs_coord _ _) (abs_coord _ _)

theorem inf_jordan (v : V 2) : |jordan v| ≤ infinityNorm v := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp (inf_bounds v).1
  obtain ⟨h₂,h₃⟩ := abs_le.mp (inf_bounds v).2
  rw [jordan,abs_le]
  constructor <;> linarith

theorem inf_scaled (x : Pop 4 b) : infinityNorm (scaled x) ≤ √b.N := by
  have h := xy_bounds (m := comp x) (counts_valid x).simplex
  simp only [scaled,infinityNorm,Budget.t,inv_inv,PiLp.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos b.sqrt_pos]
  exact max_le (mul_le_of_le_one_right b.sqrt_pos.le h.1)
    (mul_le_of_le_one_right b.sqrt_pos.le h.2)

@[simp] theorem passive_map_zero (v : V 2) : passiveMap v 0 = 3/4 * v 0 - 3/16 * v 1 := rfl
@[simp] theorem passive_map_one (v : V 2) : passiveMap v 1 = 3/4 * v 1 := rfl

theorem passive_contract (v : V 2) : infinityNorm (passiveMap v) ≤ 15/16 * infinityNorm v := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp (inf_bounds v).1
  obtain ⟨h₂,h₃⟩ := abs_le.mp (inf_bounds v).2
  simp only [infinityNorm,passive_map_zero,passive_map_one,max_le_iff,abs_le] at *
  constructor <;> constructor <;> linarith

theorem passive_iter (m : ℕ) (v : V 2) :
    infinityNorm (passiveMap^[m] v) ≤ (15/16)^m * infinityNorm v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (passive_contract _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem horizon_passive (x : Pop 4 b) :
    infinityNorm (passiveMap^[horizon b] (scaled x)) ≤ threshold :=
  (passive_iter _ _).trans ((mul_le_mul_of_nonneg_left (inf_scaled x)
    (by positivity)).trans ((horizon_return b).trans (by norm_num [threshold])))

end LogArm
end Whittle
