/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TestProfile

/-! # Uniform derivative bounds, with the constant term removed for Lipschitz biases -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
open Gaussian Support
open scoped ContDiff
variable {d k n : ℕ} {C : Cut d} {D : Arm d} {ν β K R : ℝ} {i : Branch}

def rowDegree : Branch → ℕ
  | .priority => 1
  | .optimum => 0

theorem growth_eq (i : Branch) : growth i = rowDegree i + 1 := by cases i <;> rfl

namespace Cut
variable {L : V d →L[ℝ] V d} {g : V d → ℝ} {f : ℝ → V d → ℝ}

theorem Profile.derivative_bound (H : C.Profile D k f) (hL : C.Lifts D L)
    (hR : 0 < R) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ m,
      ‖iteratedFDeriv ℝ n (C.projectedSmooth D (f β)) m‖ ≤ A*(1+‖m‖)^k := by
  obtain ⟨A,hA,hs⟩ := H.window hR
  have ht := derivConstant_nonneg L n k
  refine ⟨derivConstant L n k * (A*(1+‖C.sample D‖)^k),by positivity,?_⟩
  intro β hβ m
  have h := hs _ hβ
  rw [h.deriv hL]
  have hh (z) := h.probe_bound m z
  refine le_trans ((h.probe_test m).derivative L n 0 (.inr rfl)
    (fun z => by rw [sub_zero]; exact hh z)) ?_
  exact le_of_eq (by ring)

theorem Candidate.uniform_derivative {J : ℝ} (H : C.Candidate D ν β K J g)
    (hL : C.Lifts D L) (hn : n ≠ 0) (m : V d) :
    ‖iteratedFDeriv ℝ n (C.projectedSmooth D g) m‖ ≤
      derivConstant L n 1 * (K * ‖C.sample D‖) := by
  rw [H.smooth_input.deriv hL]
  refine (H.smooth_input.probe_test m).derivative L n (g (C.proj D m)) (.inl hn) ?_
  intro z
  rw [Real.norm_eq_abs,one_mul]
  refine (H.normal.lip.bound _ _).trans ?_
  rw [← map_sub,add_sub_cancel_left,mul_assoc]
  have ht := (C.norm_proj D _).trans ((C.sample D).le_opNorm z)
  exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp ‖z‖]) (norm_nonneg _))) H.normal.lip.pos

theorem SmoothInput.deriv_proj {A : ℝ} (H : C.SmoothInput D g A k)
    (hL : C.Lifts D L) (n : ℕ) (m : V d) :
    iteratedFDeriv ℝ n (C.projectedSmooth D g) m =
      iteratedFDeriv ℝ n (C.projectedSmooth D g) (C.proj D m) := by
  have he : C.probe D g m = C.probe D g (C.proj D m) := by
    ext z
    simp only [probe,map_add,proj_proj]
  rw [H.deriv hL,H.deriv hL n (C.proj D m),he]

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem bias_derivative (hR : 0 < R) (hn : n ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ m,
      ‖iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν β i)) m‖ ≤ A*(1+‖m‖)^(rowDegree i) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  cases i with
  | priority => exact H.bias_profile.derivative_bound hL hR n
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    refine ⟨_,mul_nonneg (derivConstant_nonneg L n 1) (mul_nonneg T.k_nonneg (norm_nonneg (C.sample D))),
      fun β _ m => ?_⟩
    rw [rowDegree,pow_zero,mul_one]
    exact (T.optimal H.2.1 H.1 H.2.2.2 β).uniform_derivative hL hn _

theorem bias_joint (n : ℕ) :
    Continuous (fun p : ℝ × V d =>
      iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν p.1 i)) p.2) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  exact H.bias_profile.joint hL n

theorem bias_project (β : ℝ) (n : ℕ) (m : V d) :
    iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν β i)) m =
    iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν β i)) (C.proj D m) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  obtain ⟨_,_,hs⟩ := H.bias_profile.window (show 0 < |β|+1 by positivity)
  exact (hs β (le_add_of_nonneg_right zero_le_one)).deriv_proj hL n m

theorem bias_smooth (β : ℝ) : ContDiff ℝ ∞ (C.projectedSmooth D (C.bias D ν β i)) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  exact H.bias_profile.smooth hL β

end Support.BranchData
end Whittle
