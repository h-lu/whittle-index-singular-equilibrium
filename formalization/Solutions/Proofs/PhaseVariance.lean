/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExactInversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The loss of squared modulus is the variance of a centered phase -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Fourier
variable {d : ℕ} {p : V d}

theorem phase_norm (u z : V d) : ‖phase u z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_chord (u z : V d) : ‖phase u z - 1‖ ≤ |dot u z| := by
  rw [phase,mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

theorem chord_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    |x| ≤ ‖Complex.exp ((2*Real.pi*x:ℝ)*Complex.I) - 1‖ := by
  rw [mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*x/2 = Real.pi*x by ring,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have ht := Real.mul_abs_le_abs_sin (x := Real.pi*x)
    (by rw [abs_mul,abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at ht
  linarith [abs_nonneg x]

def loss (p u : V d) : ℝ := 1 - ‖single p u‖^2

theorem phase_variance (hp : simplex p) (u : V d) (w : ℂ) :
    (∑ j, p j * ‖phase u (e j - p) - w‖^2) = loss p u + ‖single p u - w‖^2 := by
  have ht : ∑ j, p j = 1 := hp.2
  have hw : ⟪single p u,w⟫ = ∑ j, p j * ⟪phase u (e j - p),w⟫ := by
    simp only [single,← Complex.real_smul,sum_inner,real_inner_smul_left]
  simp only [norm_sub_sq_real,phase_norm,one_pow,mul_add,mul_sub,mul_one,sum_add_distrib,
    sum_sub_distrib,ht,← sum_mul,loss,hw]
  simp_rw [mul_left_comm (p _) (2:ℝ),← mul_sum]
  ring

theorem loss_eq (hp : simplex p) (u : V d) :
    loss p u = ∑ j, p j * ‖phase u (e j - p) - single p u‖^2 := by
  rw [phase_variance hp,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

theorem loss_pos (hp : simplex p) (u : V d) : 0 ≤ loss p u := by
  rw [loss_eq hp]
  exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)

theorem quad_center (hp : simplex p) (u : V d) :
    quad (catCov p) u = ∑ i, p i * (dot u (e i - p))^2 := by
  have ht : ∑ i, p i = 1 := hp.2
  have he : ∑ i, p i*u i = dot u p := dot_comm p u
  rw [quad_cat]
  have hi (i) : p i * (dot u (e i-p))^2 =
      p i*(u i)^2 - p i*u i*(2*dot u p) + p i*(dot u p)^2 := by rw [dot_sub,dot_e]; ring
  simp only [hi,sum_add_distrib,sum_sub_distrib,← sum_mul,ht,he]
  ring

theorem loss_le (hp : simplex p) (u : V d) : loss p u ≤ quad (catCov p) u := by
  refine (le_add_of_nonneg_right (sq_nonneg ‖single p u - 1‖)).trans ?_
  rw [← phase_variance hp,quad_center hp]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
  exact (pow_le_pow_left₀ (norm_nonneg _) (phase_chord _ _) 2).trans_eq (sq_abs _)

theorem phase_deviation (hp : simplex p) (u : V d) (j : State d) :
    p j * ‖phase u (e j - p) - single p u‖^2 ≤ loss p u := by
  rw [loss_eq hp]
  exact single_le_sum (f := fun i => p i * ‖phase u (e i - p) - single p u‖^2)
    (fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)) (mem_univ j)

end Fourier
end Whittle
