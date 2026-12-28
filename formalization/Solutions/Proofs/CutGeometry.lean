/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ChangeMass
public import Solutions.Proofs.Attraction
public import Whittle.Support.CutAnalysis

/-! # The threshold transition and its columns on the zero-mass space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {x y : V d}

theorem mass_add (x y : V d) : mass (x+y) = mass x + mass y := by
  simp [mass,sum_add_distrib]

theorem mass_sub (x y : V d) : mass (x-y) = mass x - mass y := by
  simp [mass,sum_sub_distrib]

theorem mass_smul (a : ℝ) (x : V d) : mass (a • x) = a * mass x := by
  simp [mass,mul_sum]

theorem simplex.tangent_sub (hx : simplex x) (hy : simplex y) : x-y ∈ tangent d := by
  rw [mem_tangent,mass_sub,hx.2,hy.2,sub_self]

namespace Cut
variable {C : Cut d} {D : Arm d}

theorem A_apply (C : Cut d) (D : Arm d) (x : V d) (j) :
    C.A D x j = ∑ i, x i * D.P (C.high i) i j := linear_transpose_apply _ _ _

theorem B_apply (C : Cut d) (D : Arm d) (u : V d) :
    C.B D u = ∑ i, u i • C.change D i := by
  ext k
  simp [B,linear_apply,vsum_apply,mul_comm]

@[simp] theorem B_e (C : Cut d) (D : Arm d) (i) : C.B D (e i) = C.change D i := by
  simp [B_apply,e_apply,ite_smul]

theorem change_mem (C : Cut d) (hD : D.Stochastic) (i) : C.change D i ∈ tangent d :=
  (hD.2 _ _).tangent_sub (hD.2 _ _)

theorem B_mem (C : Cut d) (hD : D.Stochastic) (u) : C.B D u ∈ tangent d := by
  rw [B_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (C.change_mem hD i)

theorem A_mass (C : Cut d) (hD : D.Stochastic) (x) : mass (C.A D x) = mass x := by
  simp only [mass,A_apply]
  rw [sum_comm]
  simp only [← mul_sum,hD.total,mul_one]

theorem A_mem (C : Cut d) (hD : D.Stochastic) (hx : x ∈ tangent d) : C.A D x ∈ tangent d := by
  rwa [mem_tangent,A_mass _ hD,← mem_tangent]

theorem pow_mem (C : Cut d) (hD : D.Stochastic) (hx : x ∈ tangent d) (n : ℕ) :
    (C.A D ^ n) x ∈ tangent d := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact C.A_mem hD ih

theorem drift_mem (C : Cut d) (hD : D.Stochastic) (hx : x ∈ tangent d) (u) :
    C.drift D x u ∈ tangent d :=
  Submodule.add_mem _ (C.A_mem hD hx) (C.B_mem hD u)

theorem H_dot (C : Cut d) (x : V d) : dot C.H x = through x C.j := by
  have h : univ.filter (fun i => i ≤ C.j) = Iic C.j := by ext; simp
  simp [dot,H,bit,high,through,ite_mul,← sum_filter,h]

theorem Singular.H (h : C.Singular D) : dot C.H C.p = C.q := by
  rw [H_dot]
  exact h.2.2

theorem Singular.A (h : C.Singular D) : C.A D C.p = C.p := by
  ext j
  have he : D.fluid C.q C.p = C.p := h.1.2.2.2
  have ht := congrArg (fun x : V d => x j) he
  simp only [Arm.fluid_apply,h.occupation,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,↓reduceIte] at ht
  rw [A_apply]
  exact ht

theorem power_apply (C : Cut d) (hD : D.Stochastic) (n : ℕ) (x : V d) (j : State d) :
    (C.A D ^ n) x j = ∑ i, x i * ((Arm.single hD C.high).mat ^ n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply,mul_ite]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,A_apply,pow_succ]
    simp_rw [ih,Matrix.mul_apply]
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
    rfl

end Cut
end Whittle
