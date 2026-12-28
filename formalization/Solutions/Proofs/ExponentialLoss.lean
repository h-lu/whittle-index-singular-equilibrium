/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SlackCost
public import Solutions.Proofs.SlackNeighborhood
public import Solutions.Proofs.Loss

/-! # Exponential loss at a regular or tied cut when the implemented quota is exact -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {D : Arm d} {p : V d} {q c C : ℝ} {b : Budget}

namespace Arm

def RegularOrTied (D : Arm d) (q : ℝ) (p : V d) :=
  Regular q p ∨ ∃ j l : State d, l.val = j.val + 1 ∧ atCut q p j ∧ D.index j = D.index l

theorem slack_bound (D : Arm d) (ν : ℝ) {z : Pair d} (h : Feasible b z.1 z.2) :
    slackCost D ν b z ≤ ‖D.slack ν‖ := by
  have ht : ∑ i, ∑ a, fraction b z i a * ‖D.slack ν‖ = ‖D.slack ν‖ := by
    simp only [← Finset.sum_mul, fraction_total h, one_mul]
  refine le_trans ?_ ht.le
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (D.slack ν i) a).trans
        (norm_le_pi_norm (D.slack ν) i)))) (by unfold fraction; positivity)

theorem exponential_bound (hS : D.Standard) (hf : D.Fixed q p) (h : ShiftBound D q p c C) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ (b : Budget) (ι : Initial d b),
      b.alpha = q → D.RegularOrTied q p → D.lossW b ι ≤ A * exp (-a * b.N) := by
  by_cases hb : D.RegularOrTied q p
  case neg => exact ⟨1,1,one_pos,one_pos,fun _ _ _ hn => (hb hn).elim⟩
  obtain ⟨ε,ν,hε,_,hev,hs⟩ := Proofs.zeroSlackNeighborhood d D hS q p hf (by
    rcases hb with hr | ⟨j,l,hl,hj,he⟩
    · exact Or.inl hr
    · exact Or.inr ⟨j,l,hj,hl,he⟩)
  have hc := h.1
  have hC := h.2.1
  let M := 1 + ‖D.slack ν‖
  have hM : 0 < M := by unfold M; positivity
  refine ⟨c*(ε/2)^2,M*C,by positivity,mul_pos hM hC,fun b ι he _ => ?_⟩
  obtain ⟨π,H,hr⟩ := w_transfer hS.1 ι
  have hl : D.lossW b ι = ∫ m, slackCost D ν b (m,wCounts b m) ∂π.toMeasure := by
    rw [H.mean_slack hS.1,lossW,hr,he,hev]
  let B := {m | ‖proportions b m - p‖ > ε/2}
  have hi (m) (hm : ValidCounts b m) :
      slackCost D ν b (m,wCounts b m) ≤ B.indicator (fun _ => M) m := by
    by_cases hmem : m ∈ B
    · rw [Set.indicator_of_mem hmem]
      exact (D.slack_bound ν (z := (m,wCounts b m)) hm.wip_feasible).trans (lt_one_add _).le
    rw [Set.indicator_of_notMem hmem,slackCost,← hm.fraction_eq]
    have hh : |b.alpha-q| + ‖proportions b m-p‖ < ε := by
      have hle : ‖proportions b m-p‖ ≤ ε/2 := le_of_not_gt hmem
      rw [he,sub_self,abs_zero]
      linarith
    apply le_of_eq
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
    rcases (priority_pos hm.simplex b.alpha i a).eq_or_lt with ha|ha
    · rw [← ha,zero_mul]
    · rw [hs _ _ hm.simplex hh _ _ ha,mul_zero]
  have hu := h.tail H (ε/2) (by positivity)
  rw [he,sub_self,abs_zero,mul_zero,zero_add] at hu
  rw [hl]
  refine (integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
    (H.onSet.ae.mono fun _ hm => hi _ (mem_countSet.mp hm))).trans ?_
  rw [integral_indicator_const M (Set.to_countable B).measurableSet,smul_eq_mul,mul_comm]
  refine (mul_le_mul_of_nonneg_left hu hM.le).trans_eq ?_
  rw [← mul_assoc]
  congr 2
  ring

end Arm
end Whittle
