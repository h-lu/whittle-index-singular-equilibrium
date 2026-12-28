/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LocalEnvelope

/-! # Testing a signed smooth density against a possible kink -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice
open Grid
variable {k : ℕ} {f g p : V k → ℝ} {A B K t : ℝ} {w : V k}

structure TestShape (g p : V k → ℝ) (B K : ℝ) : Prop where
  nonneg : 0 ≤ B
  cont : Continuous g
  lip : ValueLip p K
  convex : ConvexOn ℝ Set.univ p
  bound : ∀ x, |g x| ≤ B * (1+‖x‖)
  move : ∀ x w, ‖w‖ ≤ k → |g (x+w)-g x| ≤ B * (1+‖x‖)*‖w‖
  gap : ∀ x w, ‖w‖ ≤ k → |midGap g w x| ≤ B * (1+‖x‖)*(‖w‖^2 + midGap p w x)

namespace TestShape
variable (hg : TestShape g p B K) (hf : Envelope f A)
include hg hf

theorem test_bound (x) : |f x*g x| ≤ (amp k A * B) * wt x := by
  rw [abs_mul]
  refine (mul_le_mul (hf.here x) (hg.bound x) (abs_nonneg _) (localB_nonneg hf.nonneg _)).trans_eq ?_
  rw [mul_comm B,mul_comm (amp k A) B,← mul_assoc,localB_mul]
  ring

theorem test_int : Integrable (fun x => f x*g x) :=
  ((wt_int k).const_mul (amp k A * B)).mono' (hf.smooth.continuous.mul hg.cont).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hg.test_bound hf x))

theorem cross (x) (hw : ‖w‖ ≤ k) :
    |(f (x+w)-f x)*(g (x+w)-g x)| ≤ amp k A * B * wt x * ‖w‖^2 := by
  rw [abs_mul]
  refine (mul_le_mul (hf.move x hw) (hg.move x w hw) (abs_nonneg _)
    ((abs_nonneg _).trans (hf.move x hw))).trans_eq ?_
  linarith only [congrArg (fun c => B*c*‖w‖^2) (localB_mul A x)]

theorem product_gap (x) (hw : ‖w‖ ≤ k) :
    |midGap (fun z => f z*g z) w x| ≤
      amp k A * B * wt x * (4*‖w‖^2 + midGap p w x) := by
  have h₁ := hg.cross hf x hw
  have h₂ := hg.cross hf x (show ‖-w‖ ≤ k by rwa [norm_neg])
  rw [norm_neg,← sub_eq_add_neg x w] at h₂
  have h₃ : |midGap f w x*g x| ≤ amp k A * B * wt x * ‖w‖^2 := by
    rw [abs_mul]
    refine (mul_le_mul (hf.gap x hw) (hg.bound x) (abs_nonneg _)
      ((abs_nonneg _).trans (hf.gap x hw))).trans_eq ?_
    linarith only [congrArg (fun c => B*c*‖w‖^2) (localB_mul A x)]
  have h₄ : |f x*midGap g w x| ≤ amp k A * B * wt x * (‖w‖^2+midGap p w x) := by
    rw [abs_mul]
    refine (mul_le_mul (hf.here x) (hg.gap x w hw) (abs_nonneg _)
      (localB_nonneg hf.nonneg _)).trans_eq ?_
    linarith only [congrArg (fun c => B*c*(‖w‖^2+midGap p w x)) (localB_mul A x)]
  simp only [midGap,abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def cellFactor (k : ℕ) (A : ℝ) := amp k A * (4*k^2+1)

omit hg hf in
theorem cellFactor_pos (k : ℕ) (ha : 0 ≤ A) : 0 ≤ cellFactor k A :=
  mul_nonneg (amp_nonneg _ ha) (by positivity)

theorem cell_gap (hu : t ≤ 1) (x) (hw : w ∈ cell 0 t) :
    |midGap (fun z => f z*g z) w x| ≤ cellFactor k A * B * (wt x * (t^2 + midGap p w x)) := by
  have hn := cell_norm hw
  have hq := gap_nonneg hg.convex x w
  refine (hg.product_gap hf x (hn.trans (mul_le_of_le_one_right (by positivity) hu))).trans ?_
  have hl : 4*‖w‖^2+midGap p w x ≤ (4*k^2+1)*(t^2+midGap p w x) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg w) hn 2,sq_nonneg t,
      mul_nonneg (sq_nonneg (k:ℝ)) hq]
  refine (mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_nonneg (amp_nonneg _ hf.nonneg)
    hg.nonneg) (wt_pos _).le)).trans_eq ?_
  unfold cellFactor
  ring

end TestShape
end Support.Lattice
end Whittle
