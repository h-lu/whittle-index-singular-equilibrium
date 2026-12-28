/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ShiftPoint

/-! # A common displacement radius for both sides of the singular cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {i : State d}

theorem Singular.near_side (h : C.Singular D) (hS : D.Standard)
    (hi : i = C.j ∨ i = C.ell) (hp : 0 < slope C D i) :
    ∀ᶠ δ : ℝ in 𝓝 0, 0 < |δ| → δ = C.s i * |δ| → C.shiftOk D δ i := by
  let v := resolvent C D (C.change D i)
  have hv : v ∈ tangent d := (C.resolve hS (C.change_mem hS.1 i)).1
  have ht : Tendsto (fun δ => |δ| / slope C D i) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun δ : ℝ => |δ| / slope C D i) from by fun_prop).tendsto 0
  have hq : Tendsto (fun δ => C.q + δ) (𝓝 (0:ℝ)) (𝓝 C.q) := by
    simpa using (show Continuous (fun δ : ℝ => C.q+δ) from by fun_prop).tendsto 0
  filter_upwards [ht.eventually (h.local_ray hS hv (C.s i * slope C D i)),
    hq.eventually (lt_mem_nhds h.1.1),hq.eventually (gt_mem_nhds h.1.2.1)]
    with δ hy h₀ h₁ hd hs
  apply h.shift_ok hS hi hp hd hs h₀ h₁
  have hh : |δ| / slope C D i * (C.s i * slope C D i) = δ := by
    rw [mul_left_comm,div_mul_cancel₀ _ hp.ne',← hs]
  simp only [hh] at hy
  exact hy

theorem Singular.shift (h : C.Singular D) (hS : D.Standard) (hp : BothPositive C D) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < |δ| → |δ| < r →
      C.shiftOk D δ (if 0 < δ then C.ell else C.j) := by
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp
    ((h.near_side hS (.inl rfl) hp.1).and (h.near_side hS (.inr rfl) hp.2))
  refine ⟨r,hr,?_⟩
  intro δ hd he
  have ht := H (y := δ) (by rwa [Real.dist_eq,sub_zero])
  split
  next hδ => exact ht.2 hd (by rw [h.s_ell,one_mul,abs_of_pos hδ])
  next hδ => exact ht.1 hd (by rw [C.s_j,neg_one_mul,abs_of_nonpos (le_of_not_gt hδ),neg_neg])

end Cut

theorem Proofs.quotaShift : QuotaShiftGoal := fun _ _ _ hS h hp => h.shift hS hp

end Whittle
