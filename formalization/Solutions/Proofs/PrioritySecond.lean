/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MeanDiscrepancy

/-! # Cubic remainder for the Whittle policy at every initial law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos)
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ}
variable (H : BranchData C D ν .priority)
include H

theorem priority_average (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : Budget, window C.q R b → ∀ π, D.StationaryW b π →
      |∫ m, discrepancyN C D ν .priority b m (wCounts b m) ∂π.toMeasure| ≤ A*b.t^2 := by
  obtain ⟨A,_,k,hA,_,ha⟩ := Proofs.residual _ _ _ _ _ H R hR
  obtain ⟨B,hB,hb⟩ := H.discrepancy_cap hR
  obtain ⟨K,hK,hk⟩ := H.2.1.action_growth H.1 hR
  obtain ⟨c,M,hc,hM,hm⟩ := H.2.1.window_tail H.1 H.2.2.2.1 hR
  refine ⟨A*K^k*(exp ((k:ℝ)^2/c)*M) + M*(1/(c/2))^2*B,by positivity,?_⟩
  intro b hw π hπ
  obtain ⟨hg,he⟩ := hm b hw π hπ
  have ht := (hg.polynomial hc k).2
  rw [(hπ.scaled_int _ (by fun_prop)).2] at ht
  let g := fun m => A*K^k*b.t^2*(1+‖C.X b m‖)^k
  have hi : (∫ m, g m ∂π.toMeasure) ≤ A*K^k*(exp ((k:ℝ)^2/c)*M)*b.t^2 := by
    unfold g
    rw [integral_const_mul,mul_right_comm (A*K^k)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
      (sq_nonneg _)
  rw [add_mul]
  refine hπ.onSet.rare_average hM.le hB.le hc he (fun _ => by unfold g; positivity) hi
    (fun m h => hb _ hw _ _ (mem_countSet.mp h).wip_feasible) ?_
  intro m h hn
  have hv := mem_countSet.mp h
  have hu : C.U b m (wCounts b m) = C.w (b.beta C.q) (C.X b m) := of_not_not hn
  refine ((ha b hw m _ hv.wip_feasible).1 rfl hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _ _).le (hk b hw _ hv).1 k)
    (by positivity : 0 ≤ A*b.t^2)).trans_eq ?_
  unfold g
  rw [mul_pow]
  ring

theorem priority_cubic (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b → ∀ ι,
      |D.lossW b ι - b.t*C.leadW D ν (b.beta C.q) - b.t^2*C.SW D ν (b.beta C.q)| ≤
        M*b.t^3 := by
  obtain ⟨M,hM,hm⟩ := H.priority_average hR
  obtain ⟨n,hn⟩ := H.2.1.exact_window H.1 H.2.2.2.1 R
  refine ⟨M,hM,n,?_⟩
  intro b hb hw ι
  obtain ⟨π,hπ,hι⟩ := Arm.w_transfer H.1.1 ι
  have hv : ν ∈ C.prices D := H.2.2.2.2
  rw [Arm.lossW,hι,hπ.second_loss H.2.1 H.1 hv (hn b hb hw _ hv),abs_mul,abs_of_pos b.t_pos]
  exact (mul_le_mul_of_nonneg_left (hm _ hw π hπ) b.t_pos.le).trans_eq (by ring)

end Support.BranchData
end Whittle
