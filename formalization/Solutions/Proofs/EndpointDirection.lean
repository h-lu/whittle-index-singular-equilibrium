/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BudgetVariance

/-! # A visible noise direction and a lower bound for zero-cost actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {w z : V d} {ν β : ℝ}

theorem Singular.positive_test (h : C.Singular D) (hD : D.Stochastic)
    {g : V d → ℝ} (hc : Continuous g) (hi : Integrable g (C.noise D)) (hp : ∀ z, 0 ≤ g z)
    (hz : z ∈ LinearMap.range (linear (C.cov D))) (he : 0 < g z) :
    0 < ∫ z, g z ∂C.noise D := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc) z he
  apply (integral_pos_iff_support_of_nonneg hp hi).mpr
  have hm : 0 < C.noise D (Metric.ball z r) := gaussian_ball (h.cov_psd hD) z hz r hr
  exact hm.trans_le (measure_mono fun y hy => (show 0 < g y from hb hy).ne')

theorem Represents.second (hw : C.Represents D w) (h : C.Singular D) (hS : D.Standard) :
    Integrable (fun z => (psi C D z)^2) (C.noise D) ∧
      0 < (∫ z, (psi C D z)^2 ∂C.noise D) := by
  have hi : Integrable (fun z => (dot w z)^2) (C.noise D) := by
    refine ((h.centered hS.1).2.2.1.const_mul (‖w‖^2)).mono'
      ((dot_continuous w).pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,← mul_pow]
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_dot w z) 2
  have he : (fun z => (psi C D z)^2) =ᵐ[C.noise D] fun z => (dot w z)^2 :=
    (h.centered hS.1).2.1.mono fun z hz => congrArg (· ^ 2) (hw z hz)
  refine ⟨hi.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  exact h.positive_test hS.1 ((dot_continuous w).pow 2) hi (fun z => sq_nonneg _)
    (LinearMap.mem_range_self (linear (C.cov D)) w) (pow_pos (hw.variance h hS) _)

structure Direction (C : Cut d) (D : Arm d) (β : ℝ) (w : V d) (a : ℝ) : Prop where
  pos : 0 < a
  visible : ∃ z ∈ LinearMap.range (linear (C.cov D)), 0 < dot w z
  grows : ∀ x ∈ tangent d, ∀ u ∈ C.actions β x, dot (C.cost D (C.endpoint D β)) u = 0 →
    dot w x - |β| + a*l1 u ≤ dot w (C.drift D x u)

theorem Strict.direction (hs : C.Strict D ν) (h : C.Singular D) (hS : D.Standard) (β : ℝ) :
    ∃ w a, C.Direction D β w a := by
  obtain ⟨w,hw⟩ := C.representation hS
  obtain ⟨a,ha,he⟩ := hs.free_bound h hS
  refine ⟨orientation β • w,a,ha,?_,?_⟩
  · let z := linear (C.cov D) w
    refine ⟨orientation β • z,Submodule.smul_mem _ _
      (LinearMap.mem_range_self _ w),?_⟩
    rw [dot_smul,dot_comm,dot_smul,← mul_assoc,orientation_square,one_mul,dot_comm]
    exact hw.variance h hS
  · intro x hx u hu hz
    rw [dot_comm,dot_comm _ (C.drift D x u),dot_smul,dot_smul,dot_comm x,
      dot_comm (C.drift D x u),hw.drift hS hx hu,← orientation_mul]
    linarith only [he _ _ _ hu hz]

end Cut
end Whittle
