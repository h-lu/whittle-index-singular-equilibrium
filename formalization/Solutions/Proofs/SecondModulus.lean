/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondTransport

/-! # Lipschitz bounds on the tangent space for both second biases -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ}

def TangentLip (g : V d → ℝ) (L : ℝ → ℝ) :=
  ∀ r : ℝ, 1 ≤ r → ∀ x ∈ tangent d, ∀ y ∈ tangent d, ‖x‖ ≤ r → ‖y‖ ≤ r →
    |g x-g y| ≤ L r * ‖x-y‖

theorem poly_gauss {r : ℝ} (hr : 1 ≤ r) (k : ℕ) : (1+r)^k ≤ exp ((k:ℝ)*r^2) := by
  exact (poly_exp r (by linarith) k).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)))

theorem Support.BranchData.second_priority (H : BranchData C D ν .priority) (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R →
      TangentLip (secondBias C D ν β .priority) (fun r => A*(1+r)^2) := by
  obtain ⟨A,hA,ha⟩ := H.second_move hR
  refine ⟨A*(1+2*‖C.H‖),by positivity,fun β hβ r hr => ?_⟩
  intro x hx y hy hx' hy'
  dsimp only
  rw [mul_right_comm A]
  exact ha β hβ r hr _ (by positivity) (C.w_move D ν β r) x hx y hy hx' hy'

theorem Support.BranchData.second_optimum (H : BranchData C D ν .optimum) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β, |β| ≤ R →
      TangentLip (secondBias C D ν β .optimum) (expQuad M) := by
  obtain ⟨A,hA,ha⟩ := H.second_move hR
  obtain ⟨B,hB,hb⟩ := H.2.1.transport_bound H.1 H.2.2.2 H.2.2.1 hR
  let M := A*(1+B)+(2+B)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,fun β hβ r hr x hx y hy hx' hy' => ?_⟩
  refine (ha β hβ r hr _ (expQuad_pos hB r).le ((hb β hβ).move hB hr)
    x hx y hy hx' hy').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have he : 1+expQuad B r ≤ (1+B)*exp (B*r^2) := by
    rw [expQuad,add_mul,one_mul]
    exact add_le_add (Real.one_le_exp (by positivity)) le_rfl
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (poly_gauss hr 2) hA) he
    (add_nonneg zero_le_one (expQuad_pos hB r).le) (by positivity)).trans ?_
  refine le_trans ?_ (expQuad_combine (by positivity : 0 ≤ A*(1+B))
    (show A*(1+B) ≤ M from le_add_of_nonneg_right (by positivity))
    (show 2+B ≤ M from le_add_of_nonneg_left (by positivity)) r)
  rw [add_mul (2:ℝ) B,Real.exp_add]
  norm_num
  exact le_of_eq (by ring)

end Whittle
