/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ConditionalConcentration

/-! # One-step propagation of shifted exponential moments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {D : Arm d} {b : Budget}

theorem Arm.run_add (D : Arm d) (π : Policy d b) (n : ℕ) (h x)
    {g f : Past d b → Pop d b → ℝ} :
    D.run π (fun u y => g u y + f u y) n h x =
      D.run π g n h x + D.run π f n h x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [Arm.run, ih, mul_add, sum_add_distrib]

namespace Concentration
def mg (c : ℝ) (b : Budget) (r : ℝ) := exp (c * b.N * (max r 0)^2)

theorem mg_mono {r s : ℝ} {c : ℝ} (hc : 0 ≤ c) (b : Budget) (h : r ≤ s) :
    mg c b r ≤ mg c b s := by
  unfold mg
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max_right _ h) _) (by positivity)

def smaller (c L : ℝ) (d : ℕ) := min (c/(4*L^2)) (rate d / 4)

theorem smaller_pos {c L : ℝ} (hc : 0 < c) (hl : 0 < L) (hd : 0 < d) :
    0 < smaller c L d := lt_min (by positivity) (by have := rate_pos hd; positivity)

theorem split_error {c L u v w : ℝ} (hc : 0 < c) (hl : 0 < L) (hd : 0 < d)
    (hv : 0 ≤ v) (h : w ≤ L * max u 0 + v) (b : Budget) :
    mg (smaller c L d) b w ≤ mg c b u + exp (rate d * b.N * v^2) := by
  have hs := (smaller_pos hc hl hd).le
  rcases le_total v (L * max u 0) with hle|hle
  · have he : max w 0 ≤ 2 * L * max u 0 := max_le (by linarith) (by positivity)
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    apply exp_le_exp.mpr
    have hk : smaller c L d * (4*L^2) ≤ c :=
      (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) he 2)
      (mul_nonneg hs b.N_real.le)).trans ?_
    exact le_trans (le_of_eq (by ring :
      smaller c L d * b.N * (2 * L * max u 0)^2 =
        smaller c L d * (4*L^2) * b.N * (max u 0)^2)) (by gcongr)
  · have he : max w 0 ≤ 2 * v := max_le (by linarith) (by positivity)
    apply le_add_of_nonneg_of_le (exp_pos _).le
    apply exp_le_exp.mpr
    have hk : smaller c L d * 4 ≤ rate d :=
      (le_div_iff₀ (by norm_num)).mp (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) he 2)
      (mul_nonneg hs b.N_real.le)).trans ?_
    rw [show smaller c L d * b.N * (2*v)^2 =
      smaller c L d * 4 * b.N * v^2 by ring]
    gcongr

def state (x : Pop d b) := proportions b (counts x)

theorem propagate (hD : D.Stochastic) {L c C C' : ℝ} (hL : D.Lip L)
    (hc : 0 < c) (hC : L * (1+C) ≤ C') (q : ℝ) (p : V d) (h : Past d b) (x : Pop d b) :
    D.run wip (fun _ y => mg (smaller c L d) b
      (‖state y - D.fluid q p‖ - C' * |b.alpha-q|)) 1 h x ≤
      mg c b (‖state x-p‖ - C*|b.alpha-q|) + bound d := by
  let a := topK Fin.val x
  have he : center D x a = D.fluid b.alpha (state x) := step_center hD x a (wip_counts x)
  let M := mg c b (‖state x-p‖ - C*|b.alpha-q|)
  let f := fun y : Pop d b => exp (rate d * b.N * ‖state y - center D x a‖^2)
  have hb : (∑ y, D.step x a y * (M + f y)) ≤ M + bound d := by
    simp only [mul_add,sum_add_distrib, Arm.step_const hD]
    exact add_le_add_right (step_bound hD x a) _
  rw [Arm.run, wip, priority, pmf_pure]
  apply le_trans _ hb
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Arm.step_nonneg hD x a y)
  rw [Arm.run]
  refine split_error hc hL.1 hD.1 (norm_nonneg (state y - center D x a)) ?_ _
  rw [he]
  have hu := norm_sub_le_norm_sub_add_norm_sub (state y) (D.fluid b.alpha (state x))
    (D.fluid q p)
  have ht := mul_le_mul_of_nonneg_left
    (le_max_left (‖state x-p‖ - C*|b.alpha-q|) 0) hL.1.le
  linarith [hL.fluid b.alpha q (state x) p,mul_le_mul_of_nonneg_right hC (abs_nonneg (b.alpha-q))]

end Concentration
end Whittle
