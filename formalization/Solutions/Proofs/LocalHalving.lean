/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LocalPriority

/-! # From fluid attraction to a halving time in the tangent dynamics -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x : V d}

theorem Singular.interior_ray (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d) :
    ∀ᶠ t : ℝ in 𝓝 0, simplex (C.p + t • x) := by
  have hp (i : State d) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ (C.p + t • x) i := by
    have ht : Tendsto (fun t : ℝ => C.p i + t * x i) (𝓝 0) (𝓝 (C.p i)) := by
      simpa using (show Continuous (fun t : ℝ => C.p i + t * x i)
        from by fun_prop).tendsto 0
    exact (ht.eventually (lt_mem_nhds (h.1.pos hS.1 hS.2.1 i))).mono fun _ ha => le_of_lt ha
  filter_upwards [eventually_all.mpr hp] with t ht
  exact ⟨ht,by rw [mass_add,mass_smul,(mem_tangent _).mp hx,h.1.simplex.2,mul_zero,add_zero]⟩

theorem Singular.local_ray (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d) (β : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, simplex (C.p + t • x) ∧
      Whittle.before (C.p + t • x) C.j < C.q + t * β ∧
      C.q + t * β < through (C.p + t • x) C.ell := by
  obtain ⟨r,hr,H⟩ := h.band hS
  have ht : Tendsto (fun t : ℝ => |C.q+t*β-C.q| + ‖C.p+t • x-C.p‖) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => |C.q+t*β-C.q| + ‖C.p+t • x-C.p‖)
      from by fun_prop).tendsto 0
  filter_upwards [h.interior_ray hS hx,ht.eventually (gt_mem_nhds hr)] with t hm ht
  exact ⟨hm,H _ _ ht⟩

theorem f_mem (C : Cut d) (hD : D.Stochastic) (β : ℝ) (hx : x ∈ tangent d) :
    C.f D β x ∈ tangent d := C.drift_mem hD hx _

theorem f_pow_mem (C : Cut d) (hD : D.Stochastic) (β : ℝ) (hx : x ∈ tangent d) (n : ℕ) :
    (C.f D β)^[n] x ∈ tangent d := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact C.f_mem hD _ ih

theorem Singular.scale_steps (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d)
    (β : ℝ) (n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (D.fluid (C.q + t * β))^[n] (C.p + t • x) = C.p + t • (C.f D β)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := (h.local_ray hS (C.f_pow_mem hS.1 β hx n) β).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    filter_upwards [ih,ht,self_mem_nhdsWithin] with t he hm ht
    rw [Function.iterate_succ_apply',he,Function.iterate_succ_apply' (C.f D β)]
    exact h.fluid_scale (le_of_lt ht) hm.1 hm.2.1.le hm.2.2.le

theorem Singular.half (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ tangent d, ‖(C.f D 0)^[k] x‖ ≤ ‖x‖ / 2 := by
  obtain ⟨k,hk,H⟩ := hu.halving hS.1 h.1
  refine ⟨k,hk,?_⟩
  intro x hx
  have hh := (h.interior_ray hS hx).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,he,hm,ht⟩ := ((h.scale_steps hS hx 0 k).and (hh.and self_mem_nhdsWithin)).exists
  have ht' : 0 < t := ht
  have hp := H _ hm
  rw [mul_zero,add_zero] at he
  simp only [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht',
    natReal,Nat.cast_ofNat,mul_div_assoc] at hp
  exact le_of_mul_le_mul_left hp ht'

end Cut
end Whittle
