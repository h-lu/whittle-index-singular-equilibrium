/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeightedInversion

/-! # First and second differences of the density throughout a cell -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
open Grid
variable {k : ℕ} {f : V k → ℝ} {A B : ℝ} {x y w : V k}

def amp (k : ℕ) (A : ℝ) := A * (1+(k:ℝ))^(k+2)
def localB (A : ℝ) (x : V k) := amp k A * wt x / (1+‖x‖)

theorem amp_nonneg (k : ℕ) (ha : 0 ≤ A) : 0 ≤ amp k A := by unfold amp; positivity

theorem localB_nonneg (ha : 0 ≤ A) (x : V k) : 0 ≤ localB A x :=
  div_nonneg (mul_nonneg (amp_nonneg _ ha) (wt_pos _).le) (by positivity)

theorem localB_mul (A : ℝ) (x : V k) :
    localB A x * (1+‖x‖) = amp k A * wt x := div_mul_cancel₀ _ (by positivity)

theorem Envelope.near (hf : Envelope f A) (h : ‖y-x‖ ≤ k) (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n f y‖ ≤ localB A x := by
  have hx := scale_le (by positivity) ((norm_sub_rev _ _).trans_le h)
  rw [localB,le_div_iff₀ (by positivity),wt,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,
    ← pow_succ',amp]
  have hl : (1+‖x‖)^(k+2) ≤ (1+‖y‖)^order k * (1+(k:ℝ))^(k+2) := by
    rw [mul_comm]
    refine (pow_le_pow_left₀ (by positivity) hx _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp)
      (show k+2 ≤ order k by unfold order; nlinarith)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf.bound n hn y) (by positivity))

theorem Envelope.here (hf : Envelope f A) (x) : |f x| ≤ localB A x := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
    (hf.near (x := x) (y := x) (by simp) 0 (by decide))

theorem Envelope.move (hf : Envelope f A) (x) (hw : ‖w‖ ≤ k) :
    |f (x+w)-f x| ≤ localB A x * ‖w‖ := by
  have h : ‖x+w-x‖ ≤ k := by rwa [add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  have hh : ‖f (x+w)-f x‖ ≤ localB A x * ‖x+w-x‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hf.smooth.differentiable (by simp) z) ?_
      (convex_closedBall x (k:ℝ)) (by simp) (by rwa [Metric.mem_closedBall,dist_eq_norm])
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    rw [← norm_iteratedFDeriv_one]
    exact hf.near hz 1 (by decide)
  rwa [add_sub_cancel_left] at hh

theorem Envelope.taylor (hf : Envelope f A) (x) (hw : ‖w‖ ≤ k) :
    |f (x+w)-(f x+fderiv ℝ f x w)| ≤ localB A x*‖w‖^2 / 2 := by
  obtain ⟨s,hs,he⟩ := expand_two hf.smooth x w
  have hn : ‖x+s • w-x‖ ≤ k := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans hw
  rw [he,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← Real.norm_eq_abs,
    diagonal]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hf.near hn 2 le_rfl) (sq_nonneg _)

theorem Envelope.gap (hf : Envelope f A) (x) (hw : ‖w‖ ≤ k) :
    |midGap f w x| ≤ localB A x*‖w‖^2 := by
  have h₁ := hf.taylor x hw
  have h₂ := hf.taylor x (show ‖-w‖ ≤ k by rwa [norm_neg])
  rw [norm_neg,map_neg,← sub_eq_add_neg x w,abs_le] at h₂
  rw [abs_le] at h₁
  rw [midGap,abs_le]
  constructor <;> linarith

end Support.Lattice
end Whittle
