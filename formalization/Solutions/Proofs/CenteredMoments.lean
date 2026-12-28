/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OnePath

/-! # Uniform second and fourth moment bounds for centered one-step increments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Trajectory.Dynamics
variable {S A : Type*} [Fintype S] [Fintype A] (D : Dynamics S A)

/-- Conditional mean with the action still to be randomized. -/
def cond (i : S) (p : PMF A) : (A → S → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ a, (p a).toReal * ∑ j, D.P i a j * f a j
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' s f := by simp [mul_sum,mul_left_comm]

theorem cond_const (i : S) (p : PMF A) (c : ℝ) : D.cond i p (fun _ _ => c) = c := by
  simp [cond,← sum_mul,D.total,pmf_total]

theorem cond_mono {i : S} {p : PMF A} {f g : A → S → ℝ} (h : ∀ a j, f a j ≤ g a j) :
    D.cond i p f ≤ D.cond i p g := pmf_mono _ fun a _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h a j) (D.pos ..)

variable {i : S} {p : PMF A} {L : A → S → ℝ} {B : ℝ}

theorem cond_linear (h : D.cond i p L = 0) (c x : ℝ) :
    D.cond i p (fun a j => c + x * L a j) = c := by
  change D.cond i p ((fun _ _ => c) + x • L) = _
  rw [map_add,map_smul,h,smul_zero,add_zero,D.cond_const]

theorem cond_sq (h : D.cond i p L = 0) (hb : ∀ a j, (L a j)^2 ≤ B) (x : ℝ) :
    D.cond i p (fun a j => (x + L a j)^2) ≤ x^2 + B := by
  refine le_trans ?_ (D.cond_linear h (x^2+B) (2*x)).le
  exact D.cond_mono fun a j => by linarith [hb a j]

omit [Fintype S] [Fintype A] in
theorem binomial_fourth (x y : ℝ) (hy : y^2 ≤ B) :
    (x+y)^4 ≤ (x^4 + 8 * B * x^2 + 3 * B^2) + 4 * x^3 * y := by
  have h₂ : y^4 ≤ B^2 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hy 2
  linarith [mul_le_mul_of_nonneg_right hy (sq_nonneg x),sq_nonneg (x*y - y^2)]

theorem cond_fourth (h : D.cond i p L = 0) (hb : ∀ a j, (L a j)^2 ≤ B) (x : ℝ) :
    D.cond i p (fun a j => (x + L a j)^4) ≤ x^4 + 8 * B * x^2 + 3 * B^2 :=
  (D.cond_mono fun a j => binomial_fourth x (L a j) (hb a j)).trans_eq
    (D.cond_linear h _ _)

end Trajectory.Dynamics
end Whittle
