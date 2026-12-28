/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianSplit
public import Solutions.Proofs.SquareCost

/-! # Uniform cost of replacing the random number of residual trials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Fourier
open Quantile
variable {n : ℕ} {a : unitInterval} {k : ℝ → ℕ}

def delta (n : ℕ) (a : unitInterval) (k : ℝ → ℕ) (t : ℝ) :=
  Real.sqrt (n-k t : ℕ) - Real.sqrt n * Real.sqrt (1-(a : ℝ))

theorem scale_factor (n : ℕ) (a : unitInterval) :
    scale n a = Real.sqrt n * Real.sqrt (a*(1-(a : ℝ))) := by
  rw [scale,mul_assoc,Real.sqrt_mul (by positivity)]

theorem delta_bound (h : Ordered n a k) : SqBound normal (delta n a k) 1 := by
  have hi : Integrable (fun x => (delta n a k x)^2) normal :=
    h.int fun j => (Real.sqrt (n-j : ℕ) - Real.sqrt n * Real.sqrt (1-(a : ℝ)))^2
  apply SqBound.real hi
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [delta]
  let m := (n : ℝ)*(1-(a : ℝ))
  have hm : 0 < m := mul_pos (by positivity) (sub_pos.mpr h.lt)
  have hX : Integrable (fun t => (X n a k t)^2) normal :=
    h.int fun j => (offset n a j)^2
  apply le_of_mul_le_mul_right _ hm
  rw [← integral_mul_const]
  refine (integral_mono (hi.mul_const m) hX ?_).trans ?_
  · intro t
    let u := Real.sqrt (n-k t : ℕ)
    have he : (delta n a k t)^2 * (u + Real.sqrt m)^2 = (X n a k t)^2 := by
      have hu : u^2 = (n-k t : ℕ) := Real.sq_sqrt (by positivity)
      rw [← mul_pow,delta,← Real.sqrt_mul (by positivity)]
      change ((u - Real.sqrt m) * (u + Real.sqrt m))^2 = _
      rw [mul_comm (u - _),← sq_sub_sq,hu,Real.sq_sqrt hm.le]
      unfold X offset m
      rw [Nat.cast_sub (h.le _)]
      ring
    dsimp only
    rw [← he]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Real.sq_sqrt hm.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) 2)
  · rw [h.x_sq,one_mul,mul_right_comm]
    exact mul_le_of_le_one_right hm.le h.lt.le

end Fourier
end Whittle
