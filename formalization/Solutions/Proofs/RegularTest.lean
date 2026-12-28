/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryPrice

/-! # Jointly Lipschitz transition tests and their invariant means -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {D : Arm d} {C : Cut d} {β : ℝ} {g : ℝ → V d → ℝ} {K : ℝ}

structure TestLip (g : ℝ → V d → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  bound : ∀ β γ x y, |g β x - g γ y| ≤ K * (‖x-y‖ + |β-γ|)

namespace TestLip

theorem cont (hg : TestLip g K) : Continuous (fun a : ℝ × V d => g a.1 a.2) := by
  have hp := hg.pos
  suffices hl : LipschitzWith ⟨2*K,by positivity⟩ (fun a : ℝ × V d => g a.1 a.2) from hl.continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Prod.dist_eq,dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
  change |g a.1 a.2 - g b.1 b.2| ≤ 2*K * max |a.1-b.1| ‖a.2-b.2‖
  refine (hg.bound _ _ _ _).trans ?_
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith [le_max_left |a.1-b.1| ‖a.2-b.2‖,le_max_right |a.1-b.1| ‖a.2-b.2‖]) hp

theorem continuous (hg : TestLip g K) (β : ℝ) : Continuous (g β) := by
  simpa only [Function.comp_def] using hg.cont.comp
    (show Continuous (fun x : V d => (β,x)) by fun_prop)

theorem fixed (hg : TestLip g K) (β : ℝ) (x y : V d) : |g β x - g β y| ≤ K * ‖x-y‖ := by
  simpa only [sub_self,abs_zero,add_zero] using hg.bound β β x y

theorem shift (hg : TestLip g K) {μ : Measure (V d)} [IsFiniteMeasure μ]
    (hi : Integrable (fun x => ‖x‖) μ) (β : ℝ) (y : V d) :
    Integrable (fun z => g β (y+z)) μ := by
  refine ((hi.const_mul K).add (integrable_const |g β y|)).mono'
    (((hg.continuous β).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  have he := hg.fixed β (y+z) y
  rw [add_sub_cancel_left] at he
  rw [Real.norm_eq_abs]
  have ht := abs_add_le (g β (y+z)-g β y) (g β y)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add_left he _)

theorem int (hg : TestLip g K) {μ : Measure (V d)} [IsFiniteMeasure μ]
    (hi : Integrable (fun x => ‖x‖) μ) (β : ℝ) : Integrable (g β) μ := by
  simpa only [zero_add] using hg.shift hi β 0

theorem next (hg : TestLip g K) (C : Cut d) (D : Arm d) :
    ∃ M, TestLip (fun β => C.Q D β (g β)) M := by
  obtain ⟨L,hL,hl⟩ := C.f_bound D
  have hp := hg.pos
  refine ⟨K*(L+1),by positivity,?_⟩
  intro β γ x y
  have hi : Integrable (fun z => ‖z‖) (C.noise D) := IsGaussian.integrable_id.norm
  rw [Cut.Q,Cut.Q,← integral_sub (hg.shift hi β _) (hg.shift hi γ _)]
  apply int_bound
  intro z
  refine (hg.bound β γ _ _).trans ?_
  rw [add_sub_add_right_eq_sub,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hl _ _ _ _) (le_add_of_nonneg_left (norm_nonneg _))) hp

end TestLip

namespace Cut

theorem wCost_lip (C : Cut d) (D : Arm d) (ν : ℝ) :
    ∃ K, TestLip (C.wCost D ν) K := by
  refine ⟨‖C.cost D ν‖ * (2 * (‖C.H‖ + 1)),by positivity,?_⟩
  intro β γ x y
  rw [wCost,wCost,← dot_sub]
  refine (abs_dot _ _).trans ?_
  rw [mul_assoc,mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (C.w_bound β γ x y).trans (mul_le_mul_of_nonneg_left
    (by nlinarith [norm_nonneg C.H,norm_nonneg (x-y),abs_nonneg (β-γ)]) (by norm_num))

def rewardIter (C : Cut d) (D : Arm d) (ν : ℝ) (n : ℕ) (β : ℝ) :=
  (C.Q D β)^[n] (C.wCost D ν β)

theorem reward_succ (C : Cut d) (D : Arm d) (ν : ℝ) (n : ℕ) (β : ℝ) :
    C.rewardIter D ν (n+1) β = C.Q D β (C.rewardIter D ν n β) :=
  Function.iterate_succ_apply' _ _ _

theorem reward_lip (C : Cut d) (D : Arm d) (ν : ℝ) (n : ℕ) :
    ∃ K, TestLip (C.rewardIter D ν n) K := by
  induction n with
  | zero => exact C.wCost_lip D ν
  | succ n ih =>
    obtain ⟨K,hg⟩ := ih
    rw [show C.rewardIter D ν (n+1) = _ from funext (C.reward_succ D ν n)]
    exact hg.next _ _

theorem Singular.reward_mean (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (ν β : ℝ) (n : ℕ) : ∫ x, C.rewardIter D ν n β x ∂C.mu D β = C.JW D ν β := by
  have hi := h.stationary hS hu β
  have := hi.1
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨K,hg⟩ := C.reward_lip D ν n
    have he : evolveW C D β (C.mu D β) = C.mu D β := hi.2.2
    have hj : Integrable (C.rewardIter D ν n β) (evolveW C D β (C.mu D β)) := by
      rw [he]
      exact hg.int (h.mu_first hS hu β) β
    rw [reward_succ,← (Cut.evolve_integral hj).2,he,ih]

end Cut
end Whittle
