/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Sampling

/-! # Binomial balance, second moment and centered tail sums -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Quantile
open Finset
variable (n : ℕ) (p : unitInterval)
def weight (k : ℕ) := (binomial n p).real {k}
def offset (k : ℕ) := (k : ℝ) - n * (p : ℝ)

theorem weight_pos (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) {k : ℕ} (hk : k ≤ n) :
    0 < weight n p k := by
  have := Nat.choose_pos hk
  unfold weight
  rw [binomial_real_singleton]
  exact mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (sub_pos.mpr hq) _)

theorem integral_weight (f : ℕ → ℝ) : (∫ x, f x ∂binomial n p) =
    ∑ k ∈ range (n+1), weight n p k * f k := by
  rw [integral_binomial,show Iic n = range (n+1) by ext i; simp]
  simp only [weight,binomial_real_singleton,smul_eq_mul]

theorem balance (k : ℕ) (hk : k ≤ n) :
    weight n p (k+1) * ((1 - (p : ℝ))*(k+1)) =
      weight n p k * ((p : ℝ)*(n-k)) := by
  rcases hk.eq_or_lt with rfl|hk
  · simp [weight,binomial_real_singleton]
  have he : (n.choose (k+1) : ℝ) * (k+1) = (n.choose k : ℝ) * (n-k) := by
    exact_mod_cast (show (n.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * (n-k : ℕ) by exact_mod_cast Nat.choose_succ_right_eq n k)
  simp only [weight,binomial_real_singleton,pow_succ]
  rw [show n-k = n-(k+1)+1 by omega,pow_succ]
  linear_combination ((p : ℝ)^k * (p : ℝ) * (1-(p : ℝ))^(n-(k+1)) * (1-(p : ℝ))) * he

theorem stein (f : ℕ → ℝ) :
    (∫ k, offset n p k * f k ∂binomial n p) =
      ∫ k, (p : ℝ)*(n-k)*(f (k+1) - f k) ∂binomial n p := by
  let g := fun k : ℕ => weight n p k * ((1-(p : ℝ))*k) * f k
  rw [integral_weight,integral_weight]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range (n+1), (g k - g (k+1)) := by
      refine sum_congr rfl fun k hk => ?_
      unfold g offset
      rw [Nat.cast_add,Nat.cast_one,balance n p k (Nat.le_of_lt_succ (mem_range.mp hk))]
      ring
    _ = 0 := by rw [sum_range_sub']; simp [g,weight,binomial_real_singleton]

theorem centered : (∫ k, offset n p k ∂binomial n p) = 0 := by
  simpa using stein n p (fun _ => 1)

theorem second : (∫ k, (offset n p k)^2 ∂binomial n p) = n * (p : ℝ) * (1-p) := by
  simp_rw [sq]
  rw [stein]
  have he (k : ℕ) : (p : ℝ)*(n-k)*(offset n p (k+1) - offset n p k) =
      n*(p : ℝ)*(1-p) - (p : ℝ)*offset n p k := by
    unfold offset
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub (integrable_binomial _) (integrable_binomial _),integral_const,integral_const_mul,
    centered,probReal_univ,one_smul,mul_zero,sub_zero]

theorem flux (i : ℕ) (hi : i ≤ n) :
    (∫ k in Set.Ioi i, offset n p k ∂binomial n p) = weight n p i * ((p : ℝ)*(n-i)) := by
  let f : ℕ → ℝ := fun k => if i < k then 1 else 0
  have hs : (Set.Ioi i).indicator (offset n p) = fun k => offset n p k * f k := by
    ext k
    simp [Set.indicator,f]
  rw [← integral_indicator measurableSet_Ioi,hs,stein,integral_weight,sum_eq_single i]
  · simp [f]
  · intro j _ hj
    rcases hj.lt_or_gt with hj|hj
    · simp [f,not_lt.mpr hj.le,not_lt.mpr (Nat.succ_le_of_lt hj)]
    · simp [f,hj,hj.trans (Nat.lt_succ_self _)]
  · simp [hi]

theorem range_law : (binomial n p).real (Set.Iic n) = 1 := by
  have hx : HasLaw id (binomial n p) (binomial n p) := ⟨aemeasurable_id,Measure.map_id⟩
  have he : Set.Iic n =ᵐ[binomial n p] Set.univ := by
    filter_upwards [ae_le_of_hasLaw_binomial hx] with x hx
    exact iff_of_true hx (Set.mem_univ _)
  rw [measureReal_congr he,probReal_univ]

end Quantile
end Whittle
