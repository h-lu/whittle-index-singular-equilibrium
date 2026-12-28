/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryGaussian

/-! # Uniform square-exponential moments for the scaled stationary counts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {π : CountLaw d} {R c K : ℝ}

instance Cut.scaled_prob (C : Cut d) (b : Budget) (π : CountLaw d) :
    IsProbabilityMeasure (C.scaledLaw b π) := by
  unfold scaledLaw
  infer_instance

theorem Cut.X_meas (C : Cut d) (b : Budget) : Measurable (C.X b) :=
  measurable_of_countable _

theorem Cut.Singular.scaled_carried (h : C.Singular D) (H : D.StationaryW b π) :
    carriedBy (tangent d) (C.scaledLaw b π) := by
  rw [scaledLaw,carriedBy.map (C.X_meas b)]
  filter_upwards [H.onSet.ae] with m hm
  exact h.X_mem (mem_countSet.mp hm)

theorem Arm.StationaryW.scaled_int (H : D.StationaryW b π) (C : Cut d) {g : V d → ℝ}
    (hg : Measurable g) : Integrable g (C.scaledLaw b π) ∧
      ∫ x, g x ∂C.scaledLaw b π = ∫ m, g (C.X b m) ∂π.toMeasure := by
  unfold Cut.scaledLaw
  exact ⟨(integrable_map_measure hg.aestronglyMeasurable
    (C.X_meas b).aemeasurable).mpr (H.onSet.integrable _),
    integral_map (C.X_meas b).aemeasurable hg.aestronglyMeasurable⟩

theorem Cut.t_norm (C : Cut d) (b : Budget) (m : Counts d) :
    b.t * ‖C.X b m‖ = ‖proportions b m-C.p‖ := by
  rw [← C.t_X,norm_smul,Real.norm_eq_abs,abs_of_pos b.t_pos]

theorem Budget.t_abs (b : Budget) (q : ℝ) : b.t * |b.beta q| = |b.alpha-q| := by
  rw [← b.t_mul_beta,abs_mul,abs_of_pos b.t_pos]

theorem Cut.tail_eq (C : Cut d) (b : Budget) (m : Counts d) (c K : ℝ) :
    tailTest b C.p C.q c K m = exp (c * (max (‖C.X b m‖ - K*|b.beta C.q|) 0)^2) := by
  rw [tailTest,mg,← C.t_norm,← b.t_abs,mul_left_comm K b.t,← mul_sub,← mul_zero b.t,
    ← mul_max_of_nonneg _ _ b.t_pos.le,mul_pow,b.t_sq,← mul_assoc,
    mul_assoc c,mul_inv_cancel₀ b.N_real.ne',mul_one,mul_zero]

def windowWeight (c R : ℝ) (x : V d) := exp (c * (‖x‖+R)^2)

theorem windowWeight_pos (c R : ℝ) (x : V d) : 0 < windowWeight c R x := exp_pos _

theorem windowWeight_cont (d : ℕ) (c R : ℝ) : Continuous (windowWeight (d := d) c R) := by
  unfold windowWeight
  fun_prop

theorem window_test (hc : 0 < c) (hK : 0 < K) (hR : 0 < R) (hw : window C.q R b)
    (m : Counts d) :
    windowWeight (c/2) R (C.X b m) ≤
      exp (c * ((K+1)*R)^2) * tailTest b C.p C.q c K m := by
  rw [windowWeight,C.tail_eq,← Real.exp_add]
  apply exp_le_exp.mpr
  let y := max (‖C.X b m‖ - K*|b.beta C.q|) 0
  have ht : ‖C.X b m‖ + R ≤ (K+1)*R + y := by
    have hu : ‖C.X b m‖ - K*|b.beta C.q| ≤ y := le_max_left _ _
    linarith [mul_le_mul_of_nonneg_left (show |b.beta C.q| ≤ R from hw) hK.le]
  have he : (‖C.X b m‖ + R)^2 ≤ 2 * (((K+1)*R)^2 + y^2) := by
    refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
    nlinarith [sq_nonneg ((K+1)*R-y)]
  change _ ≤ _ + c*y^2
  linarith [mul_le_mul_of_nonneg_left he hc.le]

theorem Cut.Singular.window_moment (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hR : 0 < R) :
    ∃ c M, 0 < c ∧ 0 < M ∧ ∀ b : Budget, window C.q R b → ∀ π, D.StationaryW b π →
      ∫ m, windowWeight c R (C.X b m) ∂π.toMeasure ≤ M := by
  obtain ⟨c,K,hc,hK,hb⟩ := shift_bound hS.1 (hu.halving hS.1 h.1)
  refine ⟨c/2,exp (c * ((K+1)*R)^2) * K,by positivity,by positivity,?_⟩
  intro b hw π H
  refine (integral_mono (H.onSet.integrable _) (H.onSet.integrable _)
    (window_test hc hK hR hw)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb b π H) (exp_pos _).le

end Whittle
