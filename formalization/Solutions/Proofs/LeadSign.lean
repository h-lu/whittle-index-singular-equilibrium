/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CostLimit
public import Solutions.Proofs.ExponentialLoss
public import Solutions.Proofs.SlackScaling
public import Solutions.Proofs.SlopePositive

/-! # Positive leading loss for a strict index gap and exponential loss near a tie -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ}

theorem Singular.both (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) :
    BothPositive C D :=
  ⟨h.positive_side hS hu (Or.inl rfl),h.positive_side hS hu (Or.inr rfl)⟩

theorem Singular.lead_positive (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hv : ν ∈ C.prices D) (hi : D.index C.ell < D.index C.j)
    (β : ℝ) : 0 < C.leadW D ν β := by
  have hI := h.stationary hS hu β
  have := hI.1
  have hm := integrable_dot (h.mu_first hS hu β) C.H
  rcases le_total 0 β with hb|hb
  · rw [h.lead_pos_side hS hu hv hb]
    apply mul_pos (mul_pos (h.both hS hu).1 (sub_pos.mpr hi))
    apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_right _ _)
      (hm.sub (integrable_const β)).pos_part).mpr
    refine (h.side_pos hS hI true (isOpen_lt continuous_const (dot_continuous C.H))
      (fun x hx => show β < dot C.H x from by change 1 ≤ dot C.H x - β at hx; linarith)).trans_le ?_
    apply measure_mono
    intro x hx
    exact ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))
  · rw [h.lead_neg_side hS hu hv hb]
    apply mul_pos (mul_pos (h.both hS hu).2 (sub_pos.mpr hi))
    apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_right _ _)
      ((integrable_const β).sub hm).pos_part).mpr
    refine (h.side_pos hS hI false (isOpen_lt (dot_continuous C.H) continuous_const)
      (fun x hx => show dot C.H x < β from by change 1 ≤ β - dot C.H x at hx; linarith)).trans_le ?_
    apply measure_mono
    intro x hx
    exact ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))

theorem Singular.tied_loss (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (ht : D.index C.ell = D.index C.j) :
    ∃ r c M : ℝ, 0 < r ∧ 0 < c ∧ 0 < M ∧
      ∀ b : Budget, |b.alpha - C.q| ≤ r → ∀ ι, D.lossW b ι ≤ M * Real.exp (-c * b.N) := by
  obtain ⟨a,ha,he⟩ := h.exact_value hS (h.both hS hu)
  obtain ⟨c,L,hL⟩ := shift_bound hS.1 (hu.halving hS.1 h.1)
  obtain ⟨u,hu',hb⟩ := h.band hS
  let ν := D.index C.j
  have hv : ν ∈ C.prices D := h.j_price hS
  let M := 1 + ‖D.slack ν‖
  have hM : 0 < M := by unfold M; positivity
  have hc := hL.1
  have hl := hL.2.1
  refine ⟨min (a/2) (u/4/(1+L)),c*(u/2)^2,M*L,by positivity,by positivity,by positivity,?_⟩
  intro b hw ι
  obtain ⟨π,H,hπ⟩ := Arm.w_transfer hS.1 ι
  have hx := he ν hv b ((hw.trans (min_le_left _ _)).trans_lt (by linarith))
  have ha' := (le_div_iff₀ (by positivity : 0 < 1+L)).mp (hw.trans (min_le_right _ _))
  have hk : C.k D ν (b.beta C.q) = 0 := by simp [k,ν,ht]
  have hval : D.lossW b ι = ∫ m, slackCost D ν b (m,wCounts b m) ∂π.toMeasure := by
    rw [H.mean_slack hS.1,Arm.lossW,hπ,show D.relaxed b.alpha = _ from hx,hk,mul_zero,sub_zero]
  let E := {m | ‖proportions b m - C.p‖ > L*|b.alpha-C.q| + u/2}
  have hi (m) (hm : ValidCounts b m) :
      slackCost D ν b (m,wCounts b m) ≤ E.indicator (fun _ => M) m := by
    by_cases hE : m ∈ E
    · rw [Set.indicator_of_mem hE]
      exact (D.slack_bound ν (z := (m,wCounts b m)) hm.wip_feasible).trans (lt_one_add _).le
    have hh : ‖proportions b m - C.p‖ ≤ L*|b.alpha-C.q| + u/2 := le_of_not_gt hE
    obtain ⟨h₁,h₂⟩ := hb b.alpha (proportions b m) (by linarith)
    rw [Set.indicator_of_notMem hE,h.scaled_cost hS hv]
    dsimp only
    rw [h.U_priority hm h₁.le h₂.le,← wCost,wCost_eq,h.j_cost hS hv,h.ell_cost hS hv]
    simp [ν,ht]
  rw [hval]
  refine (integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
    (H.onSet.ae.mono fun _ hm => hi _ (mem_countSet.mp hm))).trans ?_
  rw [integral_indicator_const M (Set.to_countable E).measurableSet,smul_eq_mul,mul_comm]
  refine (mul_le_mul_of_nonneg_left (hL.tail H (u/2) (by positivity)) hM.le).trans_eq ?_
  rw [← mul_assoc]
  congr 2
  ring

end Cut
end Whittle
