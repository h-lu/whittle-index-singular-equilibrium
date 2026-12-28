/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnPlan
public import Solutions.Proofs.WindowGeometry

/-! # Action and drift errors of every rounded return plan -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Support.FarRound
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d} {K : ℝ}
    (H : FarRound C b m l)
include H

theorem adjusted (h : C.Singular D) (hS : D.Standard) (i) :
    |(l i : ℝ)/b.N - C.adjustedPlan b m i| ≤ b.t^2 := by
  have he := H.2.error (h.return_nonneg hS H.1.1) i
  rw [C.return_eq_adjusted] at he
  have he' (v : ℝ) : (l i:ℝ)/b.N - v = ((l i:ℝ)-b.N*v)/b.N := by
    rw [sub_div,mul_div_cancel_left₀ _ b.N_real.ne']
  rw [b.t_sq,← one_div,he',abs_div,abs_of_pos b.N_real]
  exact div_le_div_of_nonneg_right he.le b.N_real.le

theorem coordinate (h : C.Singular D) (hS : D.Standard) (i) :
    |C.U b m l i - C.returnChanges (C.X b m) i| ≤ |b.beta C.q| + b.t := by
  apply le_of_mul_le_mul_left _ b.t_pos
  rw [h.far_gap H.1,mul_add,b.t_abs,← sq,add_comm]
  exact (abs_sub_le _ (C.adjustedPlan b m i) _).trans
    (add_le_add (H.adjusted h hS i) ((h.adjusted hS H.1.1).2 i).2.2)

theorem norm (h : C.Singular D) (hS : D.Standard) :
    ‖C.U b m l - C.returnChanges (C.X b m)‖ ≤ d*(|b.beta C.q| + b.t) := by
  refine (norm_le_l1 _).trans ?_
  simpa only [PiLp.sub_apply,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => H.coordinate h hS i

theorem drift (h : C.Singular D) (hS : D.Standard)
    (hb : ∀ u, ‖C.B D u‖ ≤ K*‖u‖) (hk : 0 ≤ K) :
    ‖C.drift D (C.X b m) (C.U b m l) - C.returnDrift D (C.X b m)‖ ≤
      K*d*(|b.beta C.q| + b.t) := by
  rw [← h.return_eq,Cut.drift,Cut.drift,add_sub_add_left_eq_sub,← map_sub,mul_assoc]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (H.norm h hS) hk)

end Support.FarRound
end Whittle
