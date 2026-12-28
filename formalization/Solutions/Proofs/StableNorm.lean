/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Normalized

/-! # The summable norm of the threshold dynamics on the tangent space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x y : V d} {B : ℝ}

@[simp] theorem stable_zero (C : Cut d) (D : Arm d) : stableNorm C D 0 = 0 := by
  simp [stableNorm]

theorem stable_ge (C : Cut d) (hS : D.Standard) (hx : x ∈ tangent d) :
    ‖x‖ ≤ stableNorm C D x := by
  simpa [stableNorm] using (C.norm_series hS hx).le_tsum 0 (fun _ _ => norm_nonneg _)

theorem stable_add (C : Cut d) (hS : D.Standard) (hx : x ∈ tangent d) (hy : y ∈ tangent d) :
    stableNorm C D (x+y) ≤ stableNorm C D x + stableNorm C D y := by
  unfold stableNorm
  rw [← (C.norm_series hS hx).tsum_add (C.norm_series hS hy)]
  apply (C.norm_series hS ((tangent d).add_mem hx hy)).tsum_le_tsum _
    ((C.norm_series hS hx).add (C.norm_series hS hy))
  intro n
  rw [map_add]
  exact norm_add_le _ _

theorem stable_decrease (C : Cut d) (hS : D.Standard) (hx : x ∈ tangent d) :
    stableNorm C D (C.A D x) + ‖x‖ = stableNorm C D x := by
  unfold stableNorm
  rw [(C.norm_series hS hx).tsum_eq_zero_add]
  simp only [pow_zero,one_apply_eq_self,pow_succ,mul_apply_eq_comp]
  rw [add_comm]

structure Stable (C : Cut d) (D : Arm d) (B : ℝ) : Prop where
  one : 1 ≤ B
  bound : ∀ x ∈ tangent d, stableNorm C D x ≤ B*‖x‖
  lip : ∀ x ∈ tangent d, ∀ y ∈ tangent d, |stableNorm C D x - stableNorm C D y| ≤ B*‖x-y‖
  step : ∀ x ∈ tangent d, ∀ u,
    stableNorm C D (C.drift D x u) + ‖x‖ ≤ stableNorm C D x + B*l1 u

theorem stable (C : Cut d) (hS : D.Standard) : ∃ B, C.Stable D B := by
  obtain ⟨L,r,hL,hr,hr',he⟩ := C.decay hS.1 hS.2.1
  obtain ⟨P,hP,hp⟩ := linear_bound (C.B D)
  let M := L*(1-r)⁻¹
  have hm : 0 < M := mul_pos hL (inv_pos.mpr (sub_pos.mpr hr'))
  have hb (x) (hx : x ∈ tangent d) : stableNorm C D x ≤ M*‖x‖ := by
    have ht := (C.norm_series hS hx).tsum_le_tsum (he x hx)
      (((summable_geometric_of_lt_one hr.le hr').mul_left L).mul_right ‖x‖)
    rwa [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hr.le hr'] at ht
  let B := 1+M+M*P
  have h₀ : 1 ≤ B := by unfold B; nlinarith
  have h₁ : M ≤ B := by unfold B; nlinarith
  have h₂ : M*P ≤ B := by unfold B; linarith
  have hu (x) (hx : x ∈ tangent d) : stableNorm C D x ≤ B*‖x‖ :=
    (hb _ hx).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hl (x y) (hx : x ∈ tangent d) (hy : y ∈ tangent d) :
      stableNorm C D x - stableNorm C D y ≤ B*‖x-y‖ := by
    have ht := C.stable_add hS ((tangent d).sub_mem hx hy) hy
    rw [sub_add_cancel] at ht
    exact (sub_le_iff_le_add.mpr ht).trans (hu _ ((tangent d).sub_mem hx hy))
  refine ⟨B,h₀,hu,?_,?_⟩
  · intro x hx y hy
    have ht := hl y x hy hx
    rw [norm_sub_rev] at ht
    exact abs_le.mpr ⟨by linarith,hl x y hx hy⟩
  · intro x hx u
    have hv : stableNorm C D (C.B D u) ≤ B*l1 u := by
      refine (hb _ (C.B_mem hS.1 u)).trans ((mul_le_mul_of_nonneg_left (hp u) hm.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul h₂ (norm_le_l1 _) (norm_nonneg _) (zero_le_one.trans h₀)
    rw [drift]
    linarith only [C.stable_decrease hS hx,hv,
      C.stable_add hS (C.A_mem hS.1 hx) (C.B_mem hS.1 u)]

theorem Stable.noisy (H : C.Stable D B) (hD : D.Stochastic)
    (hx : x ∈ tangent d) (u : V d) {z : V d} (hz : z ∈ tangent d) :
    stableNorm C D (C.drift D x u+z) + ‖x‖ ≤ stableNorm C D x + B*l1 u + B*‖z‖ := by
  have he := (le_abs_self _).trans (H.lip _
    ((tangent d).add_mem (C.drift_mem hD hx u) hz) _ (C.drift_mem hD hx u))
  rw [add_sub_cancel_left] at he
  linarith only [he,H.step _ hx u]

end Cut
end Whittle
