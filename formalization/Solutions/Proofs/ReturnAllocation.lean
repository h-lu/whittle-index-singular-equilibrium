/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnMass
public import Solutions.Proofs.BoundedLift

/-! # Exact tracking identities and uniform feasibility of the return allocation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {a β : ℝ} {x u : V d}

def mix (C : Cut d) (D : Arm d) : Mat d := (1-C.q) • D.P false + C.q • D.P true

theorem mix_apply (C : Cut d) (D : Arm d) (i j : State d) :
    C.mix D i j = (1-C.q) * D.P false i j + C.q * D.P true i j := by
  simp [mix]

theorem Singular.sign_return (h : C.Singular D) (i) :
    C.s i * |C.q-C.H i| = C.q-C.H i ∧ |C.q-C.H i| ≤ 1 := by
  have ha := h.1.1
  have hb := h.1.2.1
  cases hi : C.high i
  · simp [s,Cut.H,hi,bit,abs_of_pos ha,hb.le]
  · norm_num [s,Cut.H,hi,bit,natReal,abs_of_neg (sub_neg.mpr hb)]
    linarith

theorem Singular.return_allowed (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d) :
    C.returnChanges x ∈ C.actions 0 x := by
  refine ⟨fun i => mul_nonneg (abs_nonneg _) (h.residual_nonneg hS x i),?_⟩
  have he : dot C.s (C.returnChanges x) =
      C.q * mass (C.residualMass x) - dot C.H (C.residualMass x) := by
    simp only [returnChanges,dot,vec_apply,mass,← mul_assoc,
      fun i => (h.sign_return i).1,sub_mul,sum_sub_distrib,mul_sum]
  rw [he,residual_mass h hx,residualMass,dot_add,dot_smul,h.H]
  ring

theorem Singular.return_bound (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d) :
    ‖C.returnChanges x‖ ≤ C.tau x := by
  refine (norm_le_l1 _).trans ?_
  rw [← residual_mass h hx]
  apply sum_le_sum
  intro i _
  rw [abs_of_nonneg ((h.return_allowed hS hx).1 i)]
  exact mul_le_of_le_one_left (h.residual_nonneg hS _ i) (h.sign_return i).2

theorem Singular.mix_decomp (h : C.Singular D) (x : V d) :
    C.A D (C.residualMass x) + C.B D (C.returnChanges x) =
      linear (C.mix D).transpose (C.residualMass x) := by
  ext j
  rw [PiLp.add_apply,A_apply,B_apply,vsum_apply,linear_transpose_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ha := h.1.1
  have hb := h.1.2.1
  cases hi : C.high i <;>
    simp [change,Arm.row,returnChanges,Cut.H,hi,bit,mix_apply,abs_of_pos ha,
      abs_of_neg (sub_neg.mpr hb)] <;> ring

theorem Singular.return_eq (h : C.Singular D) (x : V d) :
    C.drift D x (C.returnChanges x) = C.returnDrift D x := by
  change _ = linear (C.mix D).transpose (C.residualMass x) - C.tau x • C.p
  rw [← h.mix_decomp,residualMass,map_add,map_smul,h.A,drift]
  abel

theorem return_homogeneous (C : Cut d) (D : Arm d) (ha : 0 ≤ a) (x : V d) :
    C.returnDrift D (a • x) = a • C.returnDrift D x := by
  simp only [returnDrift,residualMass,tau_smul _ ha,← smul_smul,← smul_add,
    map_smul,smul_sub]

@[simp] theorem return_zero (C : Cut d) (D : Arm d) : C.returnDrift D 0 = 0 := by
  simp [returnDrift,residualMass]

theorem Singular.return_mem (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d) :
    C.returnDrift D x ∈ tangent d := h.return_eq x ▸ C.drift_mem hD hx (C.returnChanges x)

theorem Singular.return_iter_mem (h : C.Singular D) (hD : D.Stochastic)
    (hx : x ∈ tangent d) (n : ℕ) : (C.returnDrift D)^[n] x ∈ tangent d := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.return_mem hD ih

theorem Singular.track (h : C.Singular D) (hS : D.Standard) (hx : x ∈ tangent d)
    (δ : ℝ) {y : V d} (hu : u ∈ C.actions β y) :
    u + C.returnChanges x + C.w δ 0 ∈ C.actions (β+δ) (y+x) := by
  have ha := h.return_allowed hS hx
  have hw := h.w_mem δ 0
  refine ⟨fun i => add_nonneg (add_nonneg (hu.1 i) (ha.1 i)) (hw.1 i),?_⟩
  rw [dot_add,dot_add,hu.2,ha.2,hw.2,dot_add]
  simp only [dot,PiLp.zero_apply,mul_zero,sum_const_zero]
  ring

theorem Singular.return_lip (h : C.Singular D) (hS : D.Standard) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y, ‖C.returnDrift D x - C.returnDrift D y‖ ≤ L*‖x-y‖ := by
  obtain ⟨K,hK,hk⟩ := h.tau_bound hS
  let T := linear (C.mix D).transpose
  obtain ⟨P,hP,hp⟩ := linear_bound T
  refine ⟨P+K*‖T C.p-C.p‖+1,by positivity,fun x y => ?_⟩
  have he : C.returnDrift D x - C.returnDrift D y =
      T (x-y) + (C.tau x-C.tau y) • (T C.p-C.p) := by
    change (T (x+C.tau x • C.p) - C.tau x • C.p) -
      (T (y+C.tau y • C.p) - C.tau y • C.p) = _
    simp only [map_add,map_sub,map_smul,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith [hp (x-y),mul_le_mul_of_nonneg_right (hk x y) (norm_nonneg (T C.p-C.p)),
    norm_nonneg (x-y)]

end Cut
end Whittle
