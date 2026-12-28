/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PowerDecay

/-! # The discounted and undiscounted resolvents on the zero-mass space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {x y : V d} {t : ℝ}

def response (C : Cut d) (D : Arm d) (x : V d) (t : ℝ) : V d :=
  ∑' n : ℕ, (t^n) • (C.A D ^ n) x

variable (C : Cut d) (hS : D.Standard)
include hS

theorem norm_series (hx : x ∈ tangent d) :
    Summable (fun n : ℕ => ‖(C.A D ^ n) x‖) := by
  obtain ⟨L,r,_,hr,hr',h⟩ := C.decay hS.1 hS.2.1
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h x hx)
    (((summable_geometric_of_lt_one hr.le hr').mul_left L).mul_right ‖x‖)

theorem power_sum (hx : x ∈ tangent d) :
    Summable (fun n : ℕ => (C.A D ^ n) x) := (C.norm_series hS hx).of_norm

omit hS in
theorem weighted_bound (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (x : V d) :
    ‖(t^n) • x‖ ≤ ‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)

theorem response_sum (hx : x ∈ tangent d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun n : ℕ => (t^n) • (C.A D ^ n) x) :=
  (C.norm_series hS hx).of_norm_bounded (fun n => weighted_bound ht n _)

theorem response_continuous (hx : x ∈ tangent d) :
    ContinuousOn (C.response D x) (Set.Icc (0:ℝ) 1) :=
  continuousOn_tsum (f := fun (n : ℕ) (t : ℝ) => (t^n) • (C.A D ^ n) x)
    (fun _ => by fun_prop) (C.norm_series hS hx) (fun n _ ht => weighted_bound ht n _)

theorem response_mem (hx : x ∈ tangent d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    C.response D x t ∈ tangent d :=
  (C.response_sum hS hx ht).hasSum.mem (tangent d).isClosed_of_finiteDimensional
    (fun n => Submodule.smul_mem _ _ (C.pow_mem hS.1 hx n))

theorem response_eq (hx : x ∈ tangent d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    C.response D x t = x + t • C.A D (C.response D x t) := by
  have hs := C.response_sum hS hx ht
  let T := t • (C.A D).toContinuousLinearMap
  refine hs.tsum_eq_zero_add.trans ?_
  change _ = x + T (C.response D x t)
  rw [response,T.map_tsum hs]
  simp only [pow_zero,one_smul,one_apply_eq_self]
  apply congrArg (x + ·)
  apply tsum_congr
  intro n
  rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_smul]
  change _ = t • C.A D ((t^n) • (C.A D ^ n) x)
  rw [map_smul]

omit hS in
theorem response_one (D : Arm d) (x : V d) : C.response D x 1 = resolvent C D x := by
  simp [response,Support.resolvent]

theorem resolve (hx : x ∈ tangent d) : resolvent C D x ∈ tangent d ∧
    resolvent C D x - C.A D (resolvent C D x) = x := by
  rw [← C.response_one]
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨C.response_mem hS hx ht, sub_eq_iff_eq_add.mpr ?_⟩
  simpa using C.response_eq hS hx ht

theorem fixed_zero (hx : x ∈ tangent d) (he : C.A D x = x) : x = 0 := by
  have hf (n : ℕ) : (C.A D ^ n) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,he]
  have h := (C.power_sum hS hx).tendsto_atTop_zero
  simp_rw [hf] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem resolvent_iff (hx : x ∈ tangent d) (z) :
    z = resolvent C D x ↔ z ∈ tangent d ∧ z - C.A D z = x := by
  refine ⟨fun h => h.symm ▸ C.resolve hS hx,?_⟩
  rintro ⟨hz,he⟩
  obtain ⟨ht,h⟩ := C.resolve hS hx
  exact sub_eq_zero.mp (C.fixed_zero hS ((tangent d).sub_mem hz ht) (by
    rw [map_sub]
    linear_combination (norm := abel) h - he))

end Cut

theorem Proofs.stableMatrix : StableMatrixGoal := by
  intro d D C hS h
  exact ⟨h.A,h.H,C.change_mem hS.1,C.B_mem hS.1,C.decay hS.1 hS.2.1,
    fun _ hx => ⟨C.A_mem hS.1 hx,C.power_sum hS hx,C.resolvent_iff hS hx⟩⟩

end Whittle
