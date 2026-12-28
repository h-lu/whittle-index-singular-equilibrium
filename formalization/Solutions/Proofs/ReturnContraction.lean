/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnAllocation

/-! # Block contraction from the mass removed by the return allocation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x : V d}

def mixer (h : C.Singular D) (hD : D.Stochastic) : FinChain (State d) where
  P := C.mix D
  nonneg := by
    intro i j
    rw [mix_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.1.2.1.le) (hD.nonneg _ _ _))
      (mul_nonneg h.1.1.le (hD.nonneg _ _ _))
  total := by
    intro i
    simp only [mix_apply,sum_add_distrib,← mul_sum,hD.total,mul_one,sub_add_cancel]

theorem Singular.mixer_positive (h : C.Singular D) (hS : D.Standard) :
    (mixer h hS.1).Positive := by
  let Q := Arm.single hS.1 (fun _ => false)
  obtain ⟨n,hn,ht⟩ := hS.2.1.positive hS.1 (fun _ => false)
  refine ⟨n,hn,fun i j => Q.pos_power_of_pos_entry ?_ n i j (ht i j)⟩
  intro k l hkl
  change 0 < C.mix D k l
  rw [mix_apply]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h.1.2.1) hkl)
    (mul_nonneg h.1.1.le (hS.1.nonneg _ _ _))

theorem Singular.mixer_residual (h : C.Singular D) (hS : D.Standard) (x : V d) (j) :
    C.residualMass (C.returnDrift D x) j ≤
      ∑ i, C.residualMass x i * C.mix D i j := by
  have he (l : State d) : C.returnDrift D x l + C.tau x*C.p l =
      ∑ i, C.residualMass x i * C.mix D i l := by
    change (linear (C.mix D).transpose (C.residualMass x) - C.tau x • C.p) l + _ = _
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,sub_add_cancel,linear_transpose_apply]
  have ht : C.tau (C.returnDrift D x) ≤ C.tau x := by
    apply (h.tau_le hS).mpr
    intro l
    rw [he l]
    exact sum_nonneg fun i _ => mul_nonneg (h.residual_nonneg hS _ i)
      ((mixer h hS.1).nonneg i l)
  rw [← he]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ht (h.1.simplex.1 j)) _

theorem Singular.mixer_iter (h : C.Singular D) (hS : D.Standard) (x : V d)
    (n : ℕ) (j : State d) :
    C.residualMass ((C.returnDrift D)^[n] x) j ≤
      ∑ i, C.residualMass x i * ((mixer h hS.1).mat ^ n) i j := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply,mul_ite]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    refine (h.mixer_residual hS _ j).trans
      ((sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih l)
        ((mixer h hS.1).nonneg l j)).trans_eq ?_)
    simp only [Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
    rfl

theorem Singular.tau_contract (h : C.Singular D) (hS : D.Standard) :
    ∃ k : ℕ, 0 < k ∧ ∃ η : ℝ, 0 < η ∧ ∀ x ∈ tangent d,
      C.tau ((C.returnDrift D)^[k] x) ≤ (1-η)*C.tau x := by
  let Q := mixer h hS.1
  obtain ⟨k,hk,hp⟩ := h.mixer_positive hS
  obtain ⟨⟨i,j⟩,_,he⟩ := exists_min_image univ
    (fun p : State d × State d => (Q.mat ^ k) p.1 p.2) ⟨(C.j,C.j),mem_univ _⟩
  let η := (Q.mat ^ k) i j
  refine ⟨k,hk,η,hp i j,?_⟩
  intro x hx
  let y := (C.returnDrift D)^[k] x
  have hy := h.return_iter_mem hS.1 hx k
  let a := fun l => ∑ s, C.residualMass x s * (Q.mat^k) s l
  obtain ⟨l,hl⟩ := h.residual_zero hS y
  have h₁ : η*C.tau x ≤ a l := by
    rw [← residual_mass h hx,mul_comm,mass,sum_mul]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (he (s,l) (mem_univ _))
      (h.residual_nonneg hS x s)
  have h₂ : ∑ l, a l = C.tau x := by
    have ht (s) : ∑ l, (Q.mat^k) s l = 1 := by simpa using Q.powers_const k 1 s
    unfold a
    rw [sum_comm,← residual_mass h hx]
    simp only [mass,← mul_sum,ht,mul_one]
  have h₃ := single_le_sum (f := fun j => a j - C.residualMass y j)
    (fun j _ => sub_nonneg.mpr (h.mixer_iter hS x k j)) (mem_univ l)
  rw [hl,sub_zero,sum_sub_distrib,h₂,show ∑ i, C.residualMass y i = C.tau y from
    residual_mass h hy] at h₃
  change C.tau y ≤ _
  linarith

end Cut
end Whittle
