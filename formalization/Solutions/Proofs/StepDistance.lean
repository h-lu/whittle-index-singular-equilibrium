/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Tail

/-! # Tracking the deterministic iterates over growing horizons -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ} {b : Budget} {D : Arm d}

theorem Budget.sqrt_one (b : Budget) : 1 ≤ Real.sqrt b.N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast b.N_pos)

theorem Budget.t_le_one (b : Budget) : b.t ≤ 1 :=
  inv_le_one_of_one_le₀ b.sqrt_one

namespace Concentration
open Real

def meanBound (d : ℕ) : ℝ := (1 + 1 / rate d) * bound d

theorem meanBound_pos (hd : 0 < d) : 0 < meanBound d := by
  have h := rate_pos hd
  exact mul_pos (by positivity) (bound_pos hd)

theorem step_mean (hD : D.Stochastic) (x : Pop d b) (a : Move b) :
    ∑ y, D.step x a y * ‖state y - center D x a‖ ≤ meanBound d * b.t := by
  have hc := rate_pos hD.1
  have ht := b.t_pos
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (first_estimate b hc ‖state y - center D x a‖) (Arm.step_nonneg hD x a y)).trans ?_
  simp only [mg,max_eq_left (norm_nonneg _),mul_left_comm (D.step x a _) (b.t * _),← mul_sum]
  exact (mul_le_mul_of_nonneg_left (step_bound hD x a)
    (show 0 ≤ b.t * (1+1/rate d) by positivity)).trans_eq (by unfold meanBound; ring)

theorem step_tail (hD : D.Stochastic) (x : Pop d b) (a : Move b)
    (P : Pop d b → Prop) [DecidablePred P] {u : ℝ} (hu : 0 ≤ u)
    (he : ∀ y, P y → u ≤ ‖state y - center D x a‖) :
    (∑ y, if P y then D.step x a y else 0) ≤ bound d * exp (-(rate d * u^2) * b.N) := by
  have hc := rate_pos hD.1
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans (sum_le_sum ?_) (step_bound hD x a)
  intro y _
  have ht := Arm.step_nonneg hD x a y
  split
  next hy =>
    apply mul_le_mul_of_nonneg_left _ ht
    rw [exp_le_exp,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (he y hy) _) (by positivity)
  next => rw [zero_mul]; exact mul_nonneg ht (exp_pos _).le

theorem one_distance (hD : D.Stochastic) {L : ℝ} (hL : D.Lip L)
    (p : V d) (h : Past d b) (x : Pop d b) :
    D.run wip (fun _ y => ‖state y - D.fluid b.alpha p‖) 1 h x ≤
      meanBound d * b.t + ‖state x - p‖ * L := by
  let a := topK Fin.val x
  have he : center D x a = D.fluid b.alpha (state x) := step_center hD x a (wip_counts x)
  have h₁ (y : Pop d b) :
      ‖state y - D.fluid b.alpha p‖ ≤ ‖state y - center D x a‖ + ‖state x - p‖ * L := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (center D x a) _).trans (add_le_add_right ?_ _)
    rw [he,mul_comm]
    simpa using hL.fluid b.alpha b.alpha (state x) p
  rw [Arm.run,wip,priority,pmf_pure]
  refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h₁ y)
    (Arm.step_nonneg hD x a y))).trans ?_
  simp only [mul_add,sum_add_distrib,Arm.step_const hD]
  exact add_le_add_left (step_mean hD x a) _

theorem track (hD : D.Stochastic) {L : ℝ} (hL : D.Lip L) (x : Pop d b) (n : ℕ) :
    D.run wip (fun _ y => ‖state y - (D.fluid b.alpha)^[n] (state x)‖) n [] x ≤
      meanBound d * (1 + L)^n * b.t := by
  have hl := hL.1
  have hc := meanBound_pos hD.1
  have ht := b.t_pos
  induction n with
  | zero =>
    simp only [Arm.run,Function.iterate_zero_apply,sub_self,norm_zero]
    positivity
  | succ n ih =>
    rw [Function.iterate_succ_apply',Arm.run_add_time]
    refine (Arm.run_mono hD wip
      (one_distance hD hL ((D.fluid b.alpha)^[n] (state x))) n [] x).trans ?_
    rw [Arm.run_add,Arm.run_const hD,Arm.run_mul,pow_succ]
    have h := one_le_pow₀ (show (1:ℝ) ≤ 1+L by linarith) (n := n)
    have hh := mul_le_mul_of_nonneg_right ih hl.le
    nlinarith only [hh,mul_le_mul_of_nonneg_left h (mul_nonneg hc.le ht.le)]

end Concentration
end Whittle
