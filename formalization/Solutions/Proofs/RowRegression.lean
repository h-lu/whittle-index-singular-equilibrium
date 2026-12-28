/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SourceReflection

/-! # Regression of a shared innovation inside a continuous row -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian
namespace Cut
variable {d k : ℕ} {C : Cut d} {D : Arm d} {L : V d →L[ℝ] V d}

theorem reflect_integral (C : Cut d) (D : Arm d) {f : V d → ℝ}
    (hc : Continuous f) (ho : ∀ z, f (C.sample D ((C.observedSource D).reflection z)) =
      -f (C.sample D z)) : ∫ z, f z ∂C.noise D = 0 := by
  let U := (C.observedSource D).reflection
  let g := fun z => f (C.sample D z)
  have hh : Continuous g := hc.comp (C.sample D).continuous
  have ht : (∫ z, g z ∂stdGaussian (V d)) =
      ∫ z, g (U z) ∂stdGaussian (V d) := by
    exact (congrArg (fun μ => ∫ z, g z ∂μ) (stdGaussian_map U).symm).trans
      (integral_map U.continuous.aemeasurable hh.aestronglyMeasurable)
  have he (z) : g (U z) = -g z := ho z
  simp only [he,integral_neg] at ht
  rw [← C.sample_law D,integral_map (C.sample D).continuous.aemeasurable hc.aestronglyMeasurable]
  change (∫ z, g z ∂stdGaussian (V d)) = 0
  linarith only [ht]

namespace Rows
variable {f : ℝ → V d → V d → ℝ} (F : C.Rows D k f)
include F

theorem integral (β : ℝ) (m u : V d) (A : V d →L[ℝ] V d) :
    Integrable (fun z => f β (C.proj D (m+z)) (u+A z)) (C.noise D) := by
  obtain ⟨B,hB,hb⟩ := F.growth (show 0 < |β|+1 by positivity)
  have hc : Continuous (fun z => f β (C.proj D (m+z)) (u+A z)) :=
    F.joint.comp (continuous_const.prodMk
      ((continuous_const.add continuous_id).prodMk (continuous_const.add A.continuous)))
  apply (polynomial_test (M := B*(‖u‖+‖A‖)*(1+‖m‖)^k) (k := k+1) hc
    (by positivity) _ (C.noise D)).integrable
  intro z
  have ha : ‖u+A z‖ ≤ (‖u‖+‖A‖)*(1+‖z‖) := by
    linarith only [norm_add_le u (A z),A.le_opNorm z,norm_nonneg A,
      mul_nonneg (norm_nonneg u) (norm_nonneg z)]
  have hp : 1+‖C.proj D (m+z)‖ ≤ (1+‖m‖)*(1+‖z‖) := by
    linarith only [C.norm_proj D (m+z),norm_add_le m z,mul_nonneg (norm_nonneg m) (norm_nonneg z)]
  rw [Real.norm_eq_abs]
  refine (hb β (le_add_of_nonneg_right zero_le_one) _ (C.proj_mem D _) _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ha hB) (pow_le_pow_left₀
    (by positivity) hp k) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,pow_succ]
  ring

theorem regress_integral (hL : C.Lifts D L) (β : ℝ) (m u : V d) :
    (∫ z, f β (C.proj D (m+z)) (u+z) ∂C.noise D) =
      ∫ z, f β (C.proj D (m+z)) (u+C.regress D L (C.proj D z)) ∂C.noise D := by
  have hi : Integrable (fun z => f β (C.proj D (m+z)) (u+z)) (C.noise D) :=
    F.integral β m u 1
  have hj : Integrable (fun z => f β (C.proj D (m+z)) (u+C.regress D L (C.proj D z)))
      (C.noise D) := F.integral β m u ((C.regress D L).comp (C.proj D))
  rw [← sub_eq_zero,← integral_sub hi hj]
  apply C.reflect_integral D
  · exact (F.joint.comp (continuous_const.prodMk
      ((continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)))).sub
      (F.joint.comp (continuous_const.prodMk
        ((continuous_const.add continuous_id).prodMk
          (continuous_const.add ((C.regress D L).continuous.comp (C.proj D).continuous)))))
  intro z
  simp only [map_add,C.projected_reflection D]
  obtain ⟨U,hu⟩ := F.linear β _ ((C.visible D).add_mem (C.proj_mem D m)
    (C.proj_mem D (C.sample D z)))
  rw [hu,hL.reflect_sample]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  ring

end Rows
end Cut
end Whittle
