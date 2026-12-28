/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Reset
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Exact central binomial loss and its Gaussian constant (§1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Reset

open Real Finset

theorem twice_K {b : Budget} (h : b.alpha = cut.q) : b.N = 2 * b.K := by
  have hp : 0 < (b.N : ℝ) := by exact_mod_cast b.pos.trans b.lt
  change (b.K : ℝ) / b.N = 1/2 at h
  rw [div_eq_div_iff hp.ne' (by norm_num)] at h
  exact_mod_cast (show (b.N : ℝ) = 2 * b.K by linarith)

/-- The difference of successive k-weighted masses telescopes up to the midpoint. -/
theorem sum_deficit (n : ℕ) :
    ∑ i ∈ range n, (((2*n).choose i : ℝ) * ((n : ℝ) - i)) =
      ((2*n).choose n : ℝ) * n / 2 := by
  let u (i : ℕ) := ((2*n).choose i : ℝ) * i / 2
  calc
    _ = ∑ i ∈ range n, (u (i+1) - u i) := by
      apply sum_congr rfl
      intro i hi
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (2*n) i)
      have hil : i ≤ 2*n := by simp at hi; omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hil, Nat.cast_mul, Nat.cast_ofNat] at h
      unfold u
      linarith
    _ = _ := by rw [sum_range_sub]; simp [u]

theorem shortfall_formula {b : Budget} (h : b.alpha = cut.q) :
    shortfall b = ((2*b.K).choose b.K : ℝ) * (1/2 : ℝ)^(2*b.K) / 4 := by
  rw [shortfall, integral_binomial, twice_K h]
  have hk : 0 < (b.K : ℝ) := by exact_mod_cast b.pos
  let f (i : ℕ) := ((((2*b.K).choose i : ℝ) * (half : ℝ)^i *
    (1 - (half : ℝ))^(2*b.K-i)) • max ((b.K : ℝ)-i) 0)
  change (∑ i ∈ Iic (2*b.K), f i) / _ = _
  have hs : range b.K ⊆ Iic (2*b.K) := by
    intro i hi
    simp only [mem_range] at hi
    simp only [mem_Iic]; omega
  rw [← sum_subset hs (f := f) (by
    intro i _ hi
    have hi' : (b.K : ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_gt (mt mem_range.mpr hi)
    simp [f, max_eq_right (sub_nonpos.mpr hi')])]
  have hm : ∑ i ∈ range b.K, f i =
      (1/2 : ℝ)^(2*b.K) * ∑ i ∈ range b.K, (((2*b.K).choose i : ℝ) * ((b.K : ℝ) - i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    have hi' : (i : ℝ) ≤ b.K := by exact_mod_cast hil.le
    unfold f
    rw [max_eq_left (sub_nonneg.mpr hi'), smul_eq_mul, show (half : ℝ) = 1 / 2 from rfl,
        show (1:ℝ) - 1/2 = 1/2 by norm_num, mul_assoc _ ((1/2 : ℝ)^i), ← pow_add,
        Nat.add_sub_of_le (by omega : i ≤ 2*b.K)]
    ring
  rw [hm, sum_deficit, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem central_wallis (n : ℕ) :
    (((2*n).choose n : ℝ) * (1/2 : ℝ)^(2*n))^2 * (2*(n:ℝ)+1) * Wallis.W n = 1 := by
  have hf : ((2*n).choose n : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2*n)
    rw [show 2*n - n = n by omega] at h
    exact_mod_cast h
  have hp : 0 < ((2*n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Wallis.W_eq_factorial_ratio, mul_pow, ← pow_mul, show 2*n*2 = 4*n by omega,
      div_pow, one_pow]
  field_simp
  rw [← hf]
  ring

/-- Pointwise identity in N. This also controls arbitrary subsequences of even sizes. -/
theorem scaled_exact {b : Budget} (h : b.alpha = cut.q) :
    √(b.N : ℝ) * shortfall b =
      √((1 - 1 / ((b.N : ℝ) + 1)) / (16 * Wallis.W b.K)) := by
  rw [shortfall_formula h, twice_K h, Nat.cast_mul, Nat.cast_ofNat]
  have hp := Wallis.W_pos b.K
  refine (Real.sqrt_sq (by positivity : (0:ℝ) ≤ √(2 * (b.K:ℝ)) *
    (((2*b.K).choose b.K : ℝ) * (1/2 : ℝ)^(2*b.K) / 4))).symm.trans ?_
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
  have hw := central_wallis b.K
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * (b.K : ℝ)) hw]

theorem scaled_limit (B : ℕ → Budget)
    (hN : Tendsto (fun n => (B n).N) atTop atTop) (h : ∀ n, (B n).alpha = cut.q) :
    Tendsto (fun n => √((B n).N : ℝ) * shortfall (B n)) atTop
      (𝓝 (1 / √(natReal 8 * π))) := by
  have hK : Tendsto (fun n => (B n).K) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (2*k))] with n hn
    rw [twice_K (h n)] at hn
    omega
  have hn : Tendsto (fun n => ((B n).N : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hN).atTop_add tendsto_const_nhds
  have hu : Tendsto (fun n => 1 - 1 / (((B n).N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds.div_atTop hn).const_sub _
  have hv := (Wallis.tendsto_W_nhds_pi_div_two.comp hK).const_mul 16
  simp_rw [fun n => scaled_exact (h n)]
  have lim := (hu.div hv (by positivity)).sqrt
  rw [sub_zero, show (16:ℝ)*(π/2) = natReal 8 * π by norm_num [natReal]; ring,
      Real.sqrt_div (by norm_num), Real.sqrt_one] at lim
  exact lim

theorem gaussian_part :
    ratio 1 2 * (∫ g, max g 0 ∂gaussianReal 0 1) = 1 / √(natReal 8 * π) := by
  have h : (∫ x : ℝ in Set.Ioi 0, x * exp (-(1/2 : ℝ) * x^2)) = 1 := by
    have h' := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ) < 2)
      (by norm_num : (-1:ℝ) < 1) (by norm_num : (0:ℝ) < 1/2)
    norm_num [Real.rpow_neg_one, Real.Gamma_one] at h'
    simpa only [neg_mul] using h'
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hi : (fun x : ℝ => gaussianPDFReal 0 1 x • max x 0) =
      (Set.Ioi (0:ℝ)).indicator (fun x => (√(2*π))⁻¹ * (x * exp (-(1/2 : ℝ)*x^2))) := by
    funext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, max_eq_left hx.le, smul_eq_mul, gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [show -x^2 / 2 = -(1/2 : ℝ)*x^2 by ring]
      ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (0:ℝ) from hx), max_eq_right (not_lt.mp hx),
          smul_zero]
  rw [hi, integral_indicator measurableSet_Ioi, integral_const_mul, h,
    show natReal 8 * π = 2^2 * (2*π) by norm_num [natReal]; ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num)]
  norm_num [ratio, natReal]
  ring

end Reset
end Whittle
