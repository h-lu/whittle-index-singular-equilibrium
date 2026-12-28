/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ControlComparison
public import Solutions.Proofs.StepDistance

/-! # Uniform innovation bounds under arbitrary feasible finite actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}

namespace Trial

theorem conditional_center (h : C.Singular D) (hD : D.Stochastic)
    (x : Pop d b) (a : Move b) :
    center D x a = C.p + b.t • C.drift D (C.X b (counts x)) (C.U b (counts x) (activeCounts x a)) := by
  rw [center,scaled_drift h (move_feasible x a),D.step_draw_test x a (proportions b)]
  ext j
  simp only [draw_coord hD (move_feasible x a),vsum_apply,PiLp.smul_apply,smul_eq_mul,
    Arm.row_apply]

theorem centered_scale (h : C.Singular D) (hD : D.Stochastic)
    (x : Pop d b) (a : Move b) (y : Pop d b) :
    ‖state y - center D x a‖ = b.t *
      ‖C.X b (counts y) - C.drift D (C.X b (counts x)) (C.U b (counts x) (activeCounts x a))‖ := by
  rw [state,conditional_center h hD,← C.restore b (counts y),add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos b.t_pos]

theorem step_exp (h : C.Singular D) (hD : D.Stochastic)
    (x : Pop d b) (a : Move b) :
    (∑ y, D.step x a y * Real.exp (rate d *
      ‖C.X b (counts y) - C.drift D (C.X b (counts x)) (C.U b (counts x) (activeCounts x a))‖^2))
      ≤ bound d := by
  have he := step_bound hD x a
  have ht (z : ℝ) : rate d * b.N * (b.t*z)^2 = rate d*z^2 := by
    rw [mul_pow,b.t_sq,← mul_assoc,mul_assoc (rate d),mul_inv_cancel₀ b.N_real.ne',mul_one]
  change ∑ y, D.step x a y * Real.exp (rate d * b.N * ‖state y - center D x a‖^2) ≤ _ at he
  simpa only [centered_scale h hD,ht] using he

theorem xi_exp (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l) :
    (∫ z, Real.exp (rate d * ‖z‖^2) ∂xiLaw C D b m l) ≤ bound d := by
  obtain ⟨x,a,rfl,rfl⟩ := hf.joint_lift
  rw [← xi_step C hD x a (fun z => Real.exp (rate d * ‖z‖^2))]
  exact step_exp h hD x a

theorem xi_mean (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l) :
    (∫ z, ‖z‖ ∂xiLaw C D b m l) ≤ meanBound d := by
  obtain ⟨x,a,rfl,rfl⟩ := hf.joint_lift
  rw [← xi_step C hD x a (fun z => ‖z‖)]
  have he := step_mean hD x a
  simp only [centered_scale h hD,mul_left_comm (D.step x a _) b.t,← Finset.mul_sum] at he
  rw [mul_comm (meanBound d)] at he
  exact le_of_mul_le_mul_left he b.t_pos

theorem xi_centered (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l) :
    centeredCov (xiLaw C D b m l) (actualCov C D b m l) := by
  rw [xi_law h hf,← actual_cov C D hf]
  exact Draw.weighted_cov (simple hD) _

theorem next_test (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l) (g : V d → ℝ) :
    countNext D b (fun m => g (C.X b m)) (m,l) =
      ∫ z, g (C.drift D (C.X b m) (C.U b m l) + z) ∂xiLaw C D b m l := by
  rw [xiLaw,integral_draw hD,countNext]
  dsimp only
  rw [D.count_test hf]
  simp only [xi,add_sub_cancel,smul_eq_mul]

end Trial
end Whittle
