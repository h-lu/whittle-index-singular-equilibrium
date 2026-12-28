/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LatticeDecay
public import Solutions.Proofs.BranchBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Uniform Taylor bounds for a single centered categorical trial -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Fourier
variable {d : ℕ} {p : V d}

def argI (u z : V d) : ℂ := (dot u z:ℂ) * Complex.I

def raw (n : ℕ) (p u : V d) : ℂ := ∑ i, (p i:ℂ) * argI u (e i-p)^n

def cum2 (p u : V d) := raw 2 p u / 2
def cum3 (p u : V d) := raw 3 p u / 6
def cum4 (p u : V d) := raw 4 p u / 24 - cum2 p u ^ 2 / 2

theorem argI_bound (hp : simplex p) (u : V d) (i) : ‖argI u (e i-p)‖ ≤ 2*‖u‖ := by
  rw [argI,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_dot _ _).trans ?_
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (by rw [norm_e]; linarith [hp.norm_le])) (norm_nonneg _)

theorem mean_norm (hp : simplex p) (f : State d → ℂ) {K : ℝ} (hf : ∀ i, ‖f i‖ ≤ K) :
    ‖∑ i, (p i:ℂ)*f i‖ ≤ K := by
  have ht : ∑ i, p i = 1 := hp.2
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => p i * K) fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp.1 i)]
    exact mul_le_mul_of_nonneg_left (hf i) (hp.1 i)
  rw [← sum_mul,ht,one_mul]

theorem raw_bound (hp : simplex p) (u : V d) (n : ℕ) :
    ‖raw n p u‖ ≤ (2*‖u‖)^n := by
  apply mean_norm hp
  intro i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (argI_bound hp _ _) _

theorem raw_smul (n : ℕ) (p u : V d) (a : ℝ) : raw n p (a • u) = (a:ℂ)^n * raw n p u := by
  simp only [raw,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [argI,dot_comm,dot_smul,dot_comm _ u,Complex.ofReal_mul,mul_assoc,mul_pow,argI]
  ring

theorem raw_zero (hp : simplex p) (u : V d) : raw 0 p u = 1 := by
  have ht : ∑ i, p i = 1 := hp.2
  simp only [raw,pow_zero,mul_one,← Complex.ofReal_sum,ht,Complex.ofReal_one]

theorem raw_one (hp : simplex p) (u : V d) : raw 1 p u = 0 := by
  have ht : ∑ i, p i = 1 := hp.2
  have he : ∑ i, p i*u i = dot u p := dot_comm p u
  simp only [raw,pow_one,argI,← mul_assoc,← sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,
    dot_sub,dot_e,mul_sub,sum_sub_distrib,he,ht,one_mul,sub_self,Complex.ofReal_zero,zero_mul]

theorem cum2_eq (hp : simplex p) (u : V d) :
    cum2 p u = -(quad (catCov p) u : ℂ)/2 := by
  rw [cum2,quad_center hp]
  simp only [raw,argI,mul_pow,Complex.I_sq,mul_neg,mul_one,sum_neg_distrib,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem single_taylor (hp : simplex p) (u : V d) (hu : 2*‖u‖ ≤ 1) (n : ℕ) (hn : 2 ≤ n) :
    ‖single p u - ∑ j ∈ range n, raw j p u / j.factorial‖ ≤ (2*‖u‖)^n := by
  have he : single p u - ∑ j ∈ range n, raw j p u / j.factorial =
      ∑ i, (p i:ℂ)*(Complex.exp (argI u (e i-p)) -
        ∑ j ∈ range n, argI u (e i-p)^j / j.factorial) := by
    simp only [raw,single,phase,argI,sum_div,mul_sub,sum_sub_distrib,mul_sum,mul_div_assoc]
    rw [sum_comm (s := range n)]
  rw [he]
  apply mean_norm hp
  intro i
  have hx := argI_bound hp u i
  refine (Complex.exp_bound (hx.trans hu) (show 0 < n by omega)).trans
    ((mul_le_of_le_one_right (by positivity) ?_).trans (pow_le_pow_left₀ (norm_nonneg _) hx n))
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hh : 2 ≤ n.factorial := le_trans (by decide : 2 ≤ Nat.factorial 2)
    (Nat.factorial_le hn)
  have h₁ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (2:ℝ) ≤ n.factorial := by exact_mod_cast hh
  push_cast
  nlinarith

end Fourier
end Whittle
