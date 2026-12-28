/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EpochField
public import Solutions.Proofs.ScaledInnovations

/-! # Exponential comparison for a path error and the next finite-population innovation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos exp_le_exp)
namespace Epoch
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {R K L c u v w : ℝ}

def radial (c w : ℝ) := exp (c * (max w 0)^2)

theorem radial_mono {a : ℝ} (ha : a ≤ c) (w : ℝ) : radial a w ≤ radial c w :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (sq_nonneg _))

def scale (c : ℝ) (d : ℕ) (L : ℝ) := min 1 (min c (rate d)) / (3*L)^2

theorem scale_pos (hc : 0 < c) (hd : 0 < d) (hL : 0 < L) : 0 < scale c d L := by
  have := rate_pos hd
  unfold scale
  positivity

theorem split (hc : 0 < c) (hd : 0 < d) (hL : 0 < L)
    (he : w ≤ L*(1+u+v)) :
    radial (scale c d L) w ≤ exp 1 + exp (c*u^2) + exp (rate d*v^2) := by
  let t := max 1 (max u v)
  let a := min 1 (min c (rate d))
  have ht : 1 ≤ t ∧ u ≤ t ∧ v ≤ t :=
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hx : max w 0 ≤ 3*L*t := by
    refine max_le (he.trans ?_) (mul_nonneg (by positivity) (zero_le_one.trans ht.1))
    linarith only [mul_le_mul_of_nonneg_left
      (show 1+u+v ≤ 3*t by linarith [ht.1,ht.2.1,ht.2.2]) hL.le]
  have hy : scale c d L * (max w 0)^2 ≤ a*t^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hx 2)
      (scale_pos hc hd hL).le).trans ?_
    rw [mul_pow,← mul_assoc,scale,div_mul_cancel₀ _ (by positivity)]
  refine (exp_le_exp.mpr hy).trans ?_
  rcases max_choice (1:ℝ) (max u v) with ha|ha
  · rw [show t = 1 from ha,one_pow,mul_one]
    exact ((exp_le_exp.mpr (min_le_left _ _)).trans
      (le_add_of_nonneg_right (exp_pos _).le)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rcases max_choice u v with hb|hb
  · rw [show t = u from ha.trans hb]
    have hl : a ≤ c := (min_le_right _ _).trans (min_le_left _ _)
    exact ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl (sq_nonneg _))).trans
      (le_add_of_nonneg_left (exp_pos _).le)).trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [show t = v from ha.trans hb]
    have hl : a ≤ rate d := (min_le_right _ _).trans (min_le_right _ _)
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl (sq_nonneg _))).trans
      (le_add_of_nonneg_left (by positivity))

def shock (C : Cut d) (D : Arm d) (x : Pop d b) (a : Move b) (y : Pop d b) :=
  ‖C.X b (counts y) - C.drift D (C.X b (counts x)) (C.U b (counts x) (activeCounts x a))‖

theorem shock_estimate (h : C.Singular D) (hD : D.Stochastic) (x : Pop d b) (a : Move b)
    {f : Pop d b → ℝ} {B : ℝ} (he : ∀ y, f y ≤ exp 1 + B + exp (rate d*(shock C D x a y)^2)) :
    (∑ y, D.step x a y*f y) ≤ exp 1 + B + bound d := by
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (he y)
    (Arm.step_nonneg hD _ _ _)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,Arm.step_const hD]
  exact add_le_add_right (Trial.step_exp h hD x a) _

theorem far_step (h : C.Singular D) (hS : D.Standard) (hw : window C.q R b)
    {x : Pop d b} {a : Move b} (hf : FarRound C b (counts x) (activeCounts x a))
    (hb : ∀ u, ‖C.B D u‖ ≤ K*‖u‖) (hk : 0 ≤ K) (y : Pop d b) :
    ‖C.X b (counts y) - C.returnDrift D (C.X b (counts x))‖ ≤
      shock C D x a y + K*d*(R+1) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C.drift D (C.X b (counts x))
    (C.U b (counts x) (activeCounts x a))) _).trans (add_le_add le_rfl ?_)
  exact (hf.drift h hS hb hk).trans
    (mul_le_mul_of_nonneg_left (add_le_add hw b.t_le_one) (by positivity))

end Epoch
end Whittle
