/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PartScale

/-! # Uniform polynomially weighted high moments at the switching scale -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {s M c : ℝ} {μ : Measure (V d)}

theorem Support.SquareTail.rescaled (hc : 0 < c) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : SquareTail (μ.map (fun z => s⁻¹ • z)) c M) (k j : ℕ)
    (hi : Integrable (fun z => ‖z‖^(2*k)*(1+‖z‖)^j) μ) :
    (∫ z, ‖z‖^(2*k)*(1+‖z‖)^j ∂μ) ≤
      (s^2)^k*(exp (((2*k+j:ℕ):ℝ)^2/c) * M) := by
  have hq : Continuous (fun z : V d => (1+‖z‖)^(2*k+j)) := by fun_prop
  have hm : Measurable (fun z : V d => s⁻¹ • z) := by fun_prop
  obtain ⟨hv,hb⟩ := ht.polynomial hc (2*k+j)
  rw [integral_map hm.aemeasurable hq.aestronglyMeasurable] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [← integral_const_mul]
  have hj : Integrable (fun z => (1+‖s⁻¹ • z‖)^(2*k+j)) μ := hv.comp_measurable hm
  apply integral_mono hi (hj.const_mul _)
  intro z
  have he : ‖z‖ ≤ s*(1+‖s⁻¹ • z‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),mul_add,mul_one,
      mul_inv_cancel_left₀ hs.ne']
    exact le_add_of_nonneg_left hs.le
  have hu : 1+‖z‖ ≤ 1+‖s⁻¹ • z‖ := add_le_add le_rfl (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hs).mpr hs'))
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he (2*k))
    (pow_le_pow_left₀ (by positivity) hu j) (by positivity) (by positivity)).trans_eq ?_
  dsimp only
  rw [mul_pow,pow_mul s,pow_add,mul_assoc]

namespace Trial

def momentConstant (d k j : ℕ) :=
  (d:ℝ)^k * (exp (((2*k+j:ℕ):ℝ)^2/rate d) * bound d)

theorem moment_pos (hd : 0 < d) (k j) : 0 < momentConstant d k j := by
  have := bound_pos hd
  unfold momentConstant
  positivity

theorem changed_moment (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l) (k j : ℕ) :
    (∫ z, ‖z‖^(2*k)*(1+‖z‖)^j ∂partLaw C D b m l true) ≤
      momentConstant d k j * (b.t*size (C.X b m) (C.U b m l))^k := by
  obtain ⟨s,hs,hs',hb,ht⟩ := changed_scale C hD hf
  refine (ht.rescaled (rate_pos hD.1) hs hs' k j (atoms.integrable _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hb k)
    (mul_pos (exp_pos _) (bound_pos hD.1)).le).trans_eq ?_
  rw [mul_pow,momentConstant]
  ring

end Trial
end Whittle
