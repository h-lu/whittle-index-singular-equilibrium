/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ThresholdRule
public import Whittle.Support.Average

/-! # The nonnegative residual and the scale of a return allocation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {a : ℝ} {x : V d}

theorem tau_max (C : Cut d) (x : V d) :
    (∃ i, C.tau x = -x i / C.p i) ∧ ∀ j, -x j / C.p j ≤ C.tau x := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => -x i / C.p i) ⟨C.j,mem_univ _⟩
  have he : C.tau x = -x i / C.p i := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi _ (mem_univ _)⟩
  exact ⟨⟨i,he⟩,fun j => (hi j (mem_univ _)).trans_eq he.symm⟩

@[simp] theorem tau_zero (C : Cut d) : C.tau 0 = 0 := by
  obtain ⟨i,hi⟩ := (C.tau_max 0).1
  simpa using hi

theorem tau_smul (C : Cut d) (ha : 0 ≤ a) (x : V d) : C.tau (a • x) = a * C.tau x := by
  obtain ⟨i,hi⟩ := (C.tau_max (a • x)).1
  obtain ⟨j,hj⟩ := (C.tau_max x).1
  have he (k) : -(a • x) k / C.p k = a * (-x k / C.p k) := by
    simp only [PiLp.smul_apply,smul_eq_mul]
    ring
  exact le_antisymm ((hi.trans (he i)).trans_le
    (mul_le_mul_of_nonneg_left ((C.tau_max x).2 i) ha))
    (by rw [hj,← he]; exact (C.tau_max _).2 j)

theorem Singular.tau_bound (h : C.Singular D) (hS : D.Standard) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, |C.tau x - C.tau y| ≤ K*‖x-y‖ := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => C.p i) ⟨C.j,mem_univ _⟩
  have hp := h.1.pos hS.1 hS.2.1
  have hb (x y) : C.tau x-C.tau y ≤ (C.p j)⁻¹*‖x-y‖ := by
    obtain ⟨i,hi⟩ := (C.tau_max x).1
    rw [hi,inv_mul_eq_div]
    refine (sub_le_sub_left ((C.tau_max y).2 i) _).trans ?_
    rw [← sub_div]
    apply le_trans _ (div_le_div_of_nonneg_left (norm_nonneg _) (hp j) (hj i (mem_univ _)))
    apply div_le_div_of_nonneg_right _ (hp i).le
    have he := abs_le.mp (abs_coord (x-y) i)
    rw [PiLp.sub_apply] at he
    linarith
  refine ⟨(C.p j)⁻¹,inv_pos.mpr (hp _),fun x y => abs_le.mpr ⟨?_,hb x y⟩⟩
  have he := hb y x
  rw [norm_sub_rev] at he
  linarith

theorem residual_mass (h : C.Singular D) (hx : x ∈ tangent d) :
    mass (C.residualMass x) = C.tau x := by
  rw [residualMass,mass_add,mass_smul,h.1.simplex.2,(mem_tangent _).mp hx,zero_add,mul_one]

theorem Singular.tau_le (h : C.Singular D) (hS : D.Standard) :
    C.tau x ≤ a ↔ ∀ i, 0 ≤ x i + a*C.p i := by
  have hp := h.1.pos hS.1 hS.2.1
  constructor
  · intro hp' i
    linarith [(div_le_iff₀ (hp i)).mp (((C.tau_max x).2 i).trans hp')]
  · intro he
    obtain ⟨i,hi⟩ := (C.tau_max x).1
    rw [hi,div_le_iff₀ (hp i)]
    linarith [he i]

theorem Singular.residual_nonneg (h : C.Singular D) (hS : D.Standard) (x : V d) (i) :
    0 ≤ C.residualMass x i :=
  (h.tau_le hS).mp le_rfl i

theorem Singular.residual_zero (h : C.Singular D) (hS : D.Standard) (x : V d) :
    ∃ i, C.residualMass x i = 0 := by
  obtain ⟨i,hi⟩ := (C.tau_max x).1
  refine ⟨i,?_⟩
  rw [residualMass,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hi,
    div_mul_cancel₀ _ (h.1.pos hS.1 hS.2.1 i).ne',add_neg_cancel]

theorem Singular.tau_nonneg (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d) :
    0 ≤ C.tau x := by
  rw [← residual_mass h hx]
  exact sum_nonneg fun i _ => h.residual_nonneg hS _ i

theorem Singular.norm_tau (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d) :
    ‖x‖ ≤ 2*C.tau x := by
  have hy := norm_le_l1 (C.residualMass x)
  simp only [abs_of_nonneg (h.residual_nonneg hS x _)] at hy
  change _ ≤ mass (C.residualMass x) at hy
  rw [residual_mass h hx] at hy
  have he := norm_sub_le (C.residualMass x) (C.tau x • C.p)
  rw [show C.residualMass x - C.tau x • C.p = x from add_sub_cancel_right ..,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.tau_nonneg hS hx)] at he
  linarith [mul_le_mul_of_nonneg_left h.1.simplex.norm_le (h.tau_nonneg hS hx)]

end Cut
end Whittle
