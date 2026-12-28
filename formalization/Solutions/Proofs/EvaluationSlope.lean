/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LocalPriority

/-! # Price sensitivity of a threshold evaluation beyond its optimal interval -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {ν ξ : ℝ} {z z' : ℝ × V d}

theorem dot_A (C : Cut d) (D : Arm d) (x y : V d) :
    dot (C.A D x) y = ∑ i, x i * dot (D.row i (C.high i)) y := by
  simp only [dot,A_apply,sum_mul,mul_sum,mul_assoc,Arm.row_apply]
  rw [sum_comm]

theorem evaluated_dot (h : Evaluates C D ν z) {x : V d} (hx : x ∈ tangent d) :
    dot (x - C.A D x) z.2 =
      (∑ i, x i * D.r (C.high i) i) - ν * dot C.H x := by
  have he (i) := congrArg (x i * ·) (h.2 i)
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  have h₀ : ∑ i, x i = 0 := (mem_tangent _).mp hx
  simp only [Arm.charged,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,h₀,zero_mul,zero_add] at ht
  rw [dot_comm,dot_sub,dot_comm z.2 x,dot_comm z.2, dot_A,dot,dot]
  have hh : ν * ∑ i, C.H i * x i = ∑ i, x i * (ν * bit (C.high i)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [H,vec_apply]; ring
  rw [hh]
  linarith

theorem bias_change (hS : D.Standard) (h : Evaluates C D ν z) (h' : Evaluates C D ξ z')
    {x : V d} (hx : x ∈ tangent d) :
    dot x z'.2 - dot x z.2 = -(ξ-ν) * psi C D x := by
  obtain ⟨hr,he⟩ := C.resolve hS hx
  have h₀ := evaluated_dot h hr
  have h₁ := evaluated_dot h' hr
  rw [he] at h₀ h₁
  rw [h₀,h₁,psi]
  ring

theorem eval_cost (h : Evaluates C D ν z) (i : State d) :
    extendedCost C D ν z i = D.r (C.high i) i - D.r (!C.high i) i +
      ν * C.s i - dot (C.change D i) z.2 := by
  have hs : C.s i = bit (!C.high i) - bit (C.high i) := by
    cases hi : C.high i <;> norm_num [s,H,natReal,bit,hi]
  rw [extendedCost,h.2,hs,change,dot_comm _ z.2,dot_sub,dot_comm z.2,dot_comm z.2]
  simp only [Arm.charged]
  ring

theorem extended_diff (hS : D.Standard) (h : Evaluates C D ν z) (h' : Evaluates C D ξ z')
    (i : State d) :
    extendedCost C D ξ z' i - extendedCost C D ν z i = (ξ-ν) * gamma C D i := by
  rw [eval_cost h,eval_cost h',gamma,vec_apply]
  linarith [bias_change hS h h' (C.change_mem hS.1 i)]

theorem Singular.evaluates (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D) :
    Evaluates C D ν (D.gh ν) :=
  ⟨(Arm.gh_bellman hS.1 hS.2.1 ν).1,fun i => sub_eq_zero.mp (h.slack hS hv i)⟩

theorem Singular.cost_diff (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (hξ : ξ ∈ C.prices D) (i : State d) :
    C.cost D ξ i - C.cost D ν i = (ξ-ν) * gamma C D i :=
  extended_diff hS (h.evaluates hS hv) (h.evaluates hS hξ) i

end Cut
end Whittle
