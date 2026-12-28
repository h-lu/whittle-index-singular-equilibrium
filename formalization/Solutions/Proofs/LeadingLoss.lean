/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.UniformWindow

/-! # Stationary reward expansion to first order, uniformly in starts and quotas -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {B : ℕ → Budget}

def finiteCost (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget) (π : CountLaw d) :=
  ∫ x, C.wCost D ν (b.beta C.q) x ∂C.scaledLaw b π

theorem Singular.loss_compare (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hv : ν ∈ C.prices D) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ π, D.StationaryW b π → ∀ ι,
      D.wValue b ι = (∫ m, countReward D b m (wCounts b m) ∂π.toMeasure) →
      |D.lossW b ι / b.t - (C.finiteCost D ν b π - C.k D ν (b.beta C.q))| ≤ M*b.t := by
  obtain ⟨n,hn⟩ := h.exact_window hS hu R
  obtain ⟨A,hA,ha⟩ := h.action_growth hS hR
  obtain ⟨J,hJ,hj⟩ := h.fourth hS hu hR
  refine ⟨‖C.cost D ν‖*A*J,by positivity,n,?_⟩
  intro b hb hw π H ι hi
  have ht := b.t_pos
  rw [Arm.lossW,hi,h.wip_loss hS hv (hn b hb hw ν hv) H,sub_sub_sub_cancel_right,
    finiteCost,(H.scaled_int _ (C.wCost_fixed D ν _).measurable).2,
    mul_right_comm (‖C.cost D ν‖*A)]
  apply H.test_error _ (hj b hw π H) (by positivity)
  intro m hm
  rw [wCost,← dot_sub]
  refine (abs_dot _ _).trans ((mul_le_mul_of_nonneg_left
    (ha b hw m hm).2 (norm_nonneg _)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (norm_nonneg _)) (by decide)) (by positivity)

theorem Singular.leading_limit (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hv : ν ∈ C.prices D) (hb : Approaches C.q β B)
    (ι : (n : ℕ) → Initial d (B n)) :
    Tendsto (fun n => D.lossW (B n) (ι n)/(B n).t) atTop (𝓝 (C.leadW D ν β)) := by
  choose π hi he using fun n => Arm.w_transfer hS.1 (ι n)
  obtain ⟨K,hk⟩ := C.wCost_lip D ν
  have ht : Tendsto (fun n => C.finiteCost D ν (B n) (π n)) atTop (𝓝 (C.JW D ν β)) :=
    hk.convergence (h.priority_limit hS hu hb hi) hb.2
  have hc := ht.sub (((C.k_cont D ν).tendsto β).comp hb.2)
  obtain ⟨R,hR,hr⟩ := hb.window
  obtain ⟨M,_,n₀,hm⟩ := h.loss_compare hS hu hv hR
  have hl := (Budget.t_tendsto hb.1).const_mul M
  rw [mul_zero] at hl
  have hs : Tendsto (fun n => D.lossW (B n) (ι n)/(B n).t -
      (C.finiteCost D ν (B n) (π n) - C.k D ν ((B n).beta C.q))) atTop (𝓝 0) := by
    apply small_difference hl
    filter_upwards [hb.1.eventually (eventually_ge_atTop n₀)] with n hn
    exact hm _ hn (hr n) _ (hi n) _ (he n)
  simpa only [leadW,Function.comp_apply,sub_add_cancel,zero_add] using hs.add hc

theorem Singular.first_order (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hv : ν ∈ C.prices D) :
    FirstOrder C.q D.lossW (C.leadW D ν) :=
  first_of_sequences (h.lead_cont hS hu ν) (fun _ _ hb => h.leading_limit hS hu hv hb)

end Cut
end Whittle
