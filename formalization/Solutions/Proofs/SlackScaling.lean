/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.QuotaShift

/-! # Exact accounting at a displaced budget for stationary occupations and LP points -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ} {b : Budget}

theorem k_smul (C : Cut d) (D : Arm d) (ν β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    C.k D ν (t*β) = t * C.k D ν β := by
  rw [k,k]
  simp only [show max (t*β) 0 = t * max β 0 from by rw [mul_max_of_nonneg _ _ ht,mul_zero],
    show max (-(t*β)) 0 = t * max (-β) 0 from by rw [mul_max_of_nonneg _ _ ht,mul_neg,mul_zero]]
  ring

theorem Singular.local_value (h : C.Singular D) (hS : D.Standard) (hp : BothPositive C D) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν ∈ C.prices D, ∀ α : ℝ, |α - C.q| < r →
      D.relaxed α = (D.gh ν).1 + ν * α - C.k D ν (α - C.q) := by
  obtain ⟨r,hr,H⟩ := h.shift hS hp
  refine ⟨r,hr,?_⟩
  intro ν hv α ha
  by_cases he : α = C.q
  · subst α
    simp [k,h.value hS hv]
  have hh := (H _ (abs_pos.mpr (sub_ne_zero.mpr he)) ha).2.2.2.2
  rw [add_sub_cancel,h.value hS hv] at hh
  rw [hh,k]
  split
  next hδ => rw [max_eq_left hδ.le,max_eq_right (neg_nonpos.mpr hδ.le)]; ring
  next hδ =>
    rw [max_eq_right (le_of_not_gt hδ),max_eq_left (neg_nonneg.mpr (le_of_not_gt hδ))]
    ring

def ExactValue (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget) :=
  D.relaxed b.alpha = (D.gh ν).1 + ν * b.alpha - b.t * C.k D ν (b.beta C.q)

theorem Singular.exact_value (h : C.Singular D) (hS : D.Standard) (hp : BothPositive C D) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν ∈ C.prices D, ∀ b : Budget, |b.alpha - C.q| < r →
      C.ExactValue D ν b := by
  obtain ⟨r,hr,H⟩ := h.local_value hS hp
  refine ⟨r,hr,?_⟩
  intro ν hv b hb
  rw [ExactValue,H ν hv _ hb,← b.t_mul_beta,C.k_smul _ _ _ b.t_pos.le]

theorem Singular.scaled_cost (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (b : Budget) (z : Pair d) :
    slackCost D ν b z = b.t * dot (C.cost D ν) (C.U b z.1 z.2) := by
  rw [h.slack_cost hS hv,C.changed_scaled,dot_smul]

theorem Singular.occupation_loss (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (he : C.ExactValue D ν b) {ρ : PMF (Pair d)} (H : D.StationaryOccupation b ρ) :
    (D.relaxed b.alpha - ∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure) / b.t =
      (∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂ρ.toMeasure) - C.k D ν (b.beta C.q) := by
  have ht := H.mean_slack hS.1 ν
  simp only [h.scaled_cost hS hv,integral_const_mul] at ht
  rw [div_eq_iff b.t_pos.ne',show D.relaxed b.alpha = _ from he]
  linarith

theorem Singular.wip_loss (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (he : C.ExactValue D ν b) {π : CountLaw d} (H : D.StationaryW b π) :
    (D.relaxed b.alpha - ∫ m, countReward D b m (wCounts b m) ∂π.toMeasure) / b.t =
      (∫ m, dot (C.cost D ν) (C.U b m (wCounts b m)) ∂π.toMeasure) - C.k D ν (b.beta C.q) := by
  have ht := H.mean_slack hS.1 ν
  simp only [h.scaled_cost hS hv,integral_const_mul] at ht
  rw [div_eq_iff b.t_pos.ne',show D.relaxed b.alpha = _ from he]
  linarith

theorem Singular.lp_loss (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (he : C.ExactValue D ν b) {z : Occupation d} (hz : D.feasibleLP b.alpha z) :
    (D.relaxed b.alpha - D.payoffLP z) / b.t =
      (∑ i, C.cost D ν i * z i (!C.high i)) / b.t - C.k D ν (b.beta C.q) := by
  have h₁ (i) : ∑ a, z i a * D.slack ν i a = C.cost D ν i * z i (!C.high i) := by
    have ht := h.slack hS hv i
    rw [Fintype.sum_bool]
    cases hi : C.high i <;> simp [hi,cost] at ht ⊢ <;> simp [ht,mul_comm]
  have ht := hz.residual ν
  simp_rw [h₁] at ht
  rw [ht,show D.relaxed b.alpha = _ from he]
  have hh := b.t_pos
  field_simp
  ring

end Cut

theorem Proofs.occupationSlack : OccupationSlackGoal := by
  intro d D C hS h hp
  obtain ⟨r,hr,H⟩ := h.exact_value hS hp
  exact ⟨r,hr,fun ν hv b hb => ⟨fun _ hz => h.occupation_loss hS hv (H ν hv b hb) hz,
    fun _ hz => h.lp_loss hS hv (H ν hv b hb) hz⟩⟩

end Whittle
