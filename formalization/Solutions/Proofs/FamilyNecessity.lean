/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyRays
public import Solutions.Proofs.RayLimit

/-! # Total cost of a shortage and of a single split away from priority -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary
namespace Family
namespace parameters
variable {lam χ z w : ℝ} (h : parameters lam χ)
include h

theorem rank : cut.Rank (arm lam χ) := h.singular.rank_positive h.standard h.positive
theorem denom : 0 < 1-a*lam := sub_pos.mpr h.two_step_lt

theorem DW_full_step (hz : 0 ≤ z) :
    cut.DW (arm lam χ) 0 (highDiff (-z)) = z + cut.DW (arm lam χ) 0 (highDiff (a*z)) := by
  rw [h.singular.DW_step h.standard h.uniform _ (high_mem _),f_full _ _ hz,Cut.wCost,
    w_full hz,dot_smul,dot_e,h.cost]
  simp

theorem DW_short (hz : 0 ≤ z) :
    cut.DW (arm lam χ) 0 (highDiff z) = lam*z/(1-a*lam) := by
  have he := h.singular.DW_step h.standard h.uniform 0 (high_mem z)
  rw [f_short _ _ hz,neg_mul,h.DW_full_step (mul_nonneg h.lam_pos.le hz),
    Cut.wCost,w_short hz,dot_smul,dot_e,h.cost,← mul_assoc a lam z,high_smul,
    cut.DW_scaled _ _ (mul_nonneg a_pos.le h.lam_pos.le)] at he
  simp only [vec_apply,Matrix.cons_val_one,Matrix.cons_val_zero,mul_zero,zero_add] at he
  rw [eq_div_iff h.denom.ne']
  linarith only [he]

theorem DW_full (hz : 0 ≤ z) :
    cut.DW (arm lam χ) 0 (highDiff (-z)) = z/(1-a*lam) := by
  rw [h.DW_full_step hz,h.DW_short (mul_nonneg a_pos.le hz)]
  rw [eq_div_iff h.denom.ne',add_mul,div_mul_cancel₀ _ h.denom.ne']
  ring

theorem split_cost (hw : 0 < w) (hz : w < z) :
    dot (cut.cost (arm lam χ) 0) (splitChange z w) +
        cut.DW (arm lam χ) 0 (cut.drift (arm lam χ) (highDiff z) (splitChange z w)) -
        cut.DW (arm lam χ) 0 (highDiff z) = χ*w - d0 lam*w/(1-a*lam) := by
  have hp := hw.trans hz
  have hn : 0 ≤ lam*z-d0 lam*w := by
    have ht := mul_pos h.lam_pos (sub_pos.mpr hz)
    unfold d0
    linarith only [ht,mul_pos a_pos hw]
  have he : -a*z - d0 lam * splitChange z w 1 = -(lam*z-d0 lam*w) := by
    change -a*z - d0 lam * (z-w) = _
    unfold d0
    ring
  rw [high_drift,he,h.DW_full hn,h.DW_short hp.le,h.cost]
  norm_num [dot,Fin.sum_univ_three,splitChange]
  ring

theorem improvement (hw : 0 < w) (hz : w < z) (hc : χ < (lam-a)/(1-a*lam)) :
    cut.Improving (arm lam χ) (1/2) (highDiff z) (splitChange z w) := by
  have hx := high_mem z
  have hu := split_allowed hw hz
  refine ⟨hx,hu,?_⟩
  have he := (Proofs.rayPrice 3 _ _ h.standard h.singular h.uniform 0 h.zero_price
    (1/2) h.strict.mem _ hx).2 _ hu
  rw [← sub_neg,← he,h.split_cost hw hz,sub_neg,mul_div_right_comm]
  exact mul_lt_mul_of_pos_right hc hw

theorem rate (hc : χ < (lam-a)/(1-a*lam)) :
    OnWindows cut.q Budget.t (arm lam χ).gain :=
  (h.singular.improves h.standard h.uniform h.strict h.rank
    ⟨_,_,h.improvement one_pos (by norm_num : (1:ℝ) < 2) hc⟩).2

theorem necessary (he : ∀ b : Budget, ∀ ι : Initial 3 b,
    (arm lam χ).wValue b ι = (arm lam χ).hard b ι) : χ ≥ (lam-a)/(1-a*lam) := by
  by_contra! hc
  obtain ⟨c,_,hp,_,n,hn⟩ := h.rate hc 1 one_pos
  let b : Budget := ⟨7*(n+1),3*(n+1),by omega,by omega⟩
  have hw : window cut.q 1 b := by
    have hz : (b.K:ℝ) - b.N * cut.q = 0 := by
      simp only [b,cut,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [window,Budget.beta,hz,zero_div,abs_zero]
    exact zero_le_one
  let ι : Initial 3 b := PMF.pure (fun _ => 0)
  have ht := (hn b (by dsimp [b]; omega) hw ι).1
  rw [Arm.gain,← he,Arm.wValue,sub_self] at ht
  exact (mul_pos hp b.t_pos).not_ge ht

end parameters
end Family

theorem Proofs.necessity : NecessityGoal := by
  intro lam χ h D z w hw hz
  have hp := (hw.trans hz).le
  exact ⟨Family.high_mem z,Family.split_allowed hw hz,Family.f_short lam χ hp,h.f_twice hp,
    h.DW_short hp,h.split_cost hw hz,h.improvement hw hz⟩

end Whittle
