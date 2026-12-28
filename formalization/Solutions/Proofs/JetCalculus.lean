/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.JetBounds

/-! # Derivatives, linear substitutions and mean-value bounds on balls -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
open scoped ContDiff
namespace JetBounds
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : ℝ} {k l : ℕ} {f : ℝ → E → F} (H : JetBounds R k f)

theorem norm_iterated (f : E → F) (x : E) (m n : ℕ) :
    ‖iteratedFDeriv ℝ n (iteratedFDeriv ℝ m f) x‖ =
    ‖iteratedFDeriv ℝ (n+m) f x‖ := by
  induction m generalizing n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,add_zero]
  | succ m ih =>
    have ht := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := E)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
      (G := ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => E) F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).symm
      (fderiv ℝ (iteratedFDeriv ℝ m f)) x n
    rw [norm_iteratedFDeriv_fderiv,ih,add_right_comm n 1 m,add_assoc] at ht
    exact ht

include H

theorem jet (m : ℕ) :
    JetBounds R k (fun β => iteratedFDeriv ℝ m (f β)) := by
  refine ⟨fun β => (H.smooth β).iteratedFDeriv_right (by simp),fun n => ?_⟩
  simp_rw [norm_iterated]
  exact H.bound (n+m)

theorem raise (h : k ≤ l) : JetBounds R l f := by
  refine ⟨H.smooth,fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := H.bound n
  refine ⟨A,hA,fun β hβ x => (ha _ hβ x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) h) hA

theorem right (L : G →L[ℝ] E) : JetBounds R k (fun β x => f β (L x)) := by
  refine ⟨fun β => (H.smooth β).comp L.contDiff,fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := H.bound n
  refine ⟨A*(1+‖L‖)^k*‖L‖^n,by positivity,fun β hβ x => ?_⟩
  change ‖iteratedFDeriv ℝ n (f β ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (H.smooth β) x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,mul_right_comm _ (‖L‖^n),mul_assoc A,← mul_pow]
  have hp : 1+‖L x‖ ≤ (1+‖L‖)*(1+‖x‖) := by
    linarith only [L.le_opNorm x,norm_nonneg x,norm_nonneg L]
  exact mul_le_mul_of_nonneg_right ((ha β hβ (L x)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hp _) hA)) (by positivity)

theorem lip :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ r : ℝ, ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖f β x - f β y‖ ≤ A*(1+r)^k*‖x-y‖ := by
  obtain ⟨A,hA,ha⟩ := H.bound 1
  refine ⟨A,hA,fun β hβ r x y hx hy => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (H.smooth β).differentiable (by simp) z) ?_
    (convex_closedBall (0:E) r) (by simpa using hy) (by simpa using hx)
  intro z hz
  rw [← norm_iteratedFDeriv_one]
  simp only [Metric.mem_closedBall,dist_zero_right] at hz
  exact (ha β hβ z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hz) _) hA)

end JetBounds
end Whittle
