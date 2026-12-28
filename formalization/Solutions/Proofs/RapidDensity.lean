/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridParts

/-! # All derivatives of the coordinate Gaussian decay faster than every power -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
open Real (exp exp_pos)
open scoped ContDiff
namespace Support.Lattice
variable {k d : ℕ} {φ : V k → ℝ} {D : Arm d} {C : Cut d} {R : Roots d k}

structure Rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V k → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  decay : ∀ n p : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖iteratedFDeriv ℝ n f x‖*(1+‖x‖)^p ≤ A

theorem scaled_gauss_decay (T : V k ≃L[ℝ] V k) {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖a*exp (-‖T x‖^2/2)‖*(1+‖x‖)^p ≤ A := by
  let L := T.symm.toContinuousLinearMap
  refine ⟨a*((1+‖L‖)^p * exp ((p:ℝ)^2/(1/2))),by positivity,fun x => ?_⟩
  have hx : 1+‖x‖ ≤ (1+‖L‖)*(1+‖T x‖) := by
    have hi : L (T x) = x := T.symm_apply_apply x
    linarith only [hi ▸ L.le_opNorm (T x),norm_nonneg L,norm_nonneg (T x)]
  rw [Real.norm_of_nonneg (by positivity)]
  have hy : (1+‖x‖)^p ≤ (1+‖L‖)^p * (exp ((p:ℝ)^2/(1/2)) * sqWeight (1/2) (T x)) :=
    (pow_le_pow_left₀ (by positivity) hx p).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_sq_weight (by norm_num : (0:ℝ)<1/2) p (T x)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ a*exp (-‖T x‖^2/2))).trans_eq ?_
  rw [sqWeight,show -‖T x‖^2/2 = -(1/2*‖T x‖^2) by ring,Real.exp_neg]
  field_simp

theorem scaled_gauss_grad (T : V k ≃L[ℝ] V k) (a : ℝ) :
    let g := fun x => a*exp (-‖T x‖^2/2)
    ∃ L : V k →L[ℝ] (V k →L[ℝ] ℝ), fderiv ℝ g = fun x => g x • L x := by
  let S := T.toContinuousLinearMap
  let L : V k →L[ℝ] (V k →L[ℝ] ℝ) := -(S.precomp ℝ ∘L (innerSL ℝ) ∘L S)
  refine ⟨L,?_⟩
  funext x
  have hh := (((S.hasFDerivAt (x := x)).norm_sq.const_mul (-(2:ℝ)⁻¹)).exp.const_mul a).fderiv
  change fderiv ℝ (fun y => a*exp (-‖S y‖^2/2)) x = (a*exp (-‖S x‖^2/2)) • L x
  simp_rw [div_eq_inv_mul,mul_neg,← neg_mul,hh]
  ext v
  simp [L]
  ring_nf
  rfl

theorem Rapid.of_gradient (hs : ContDiff ℝ ∞ φ)
    (hb : ∀ p : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖φ x‖*(1+‖x‖)^p ≤ A)
    (L : V k →L[ℝ] (V k →L[ℝ] ℝ)) (he : fderiv ℝ φ = fun x => φ x • L x) : Rapid φ := by
  refine ⟨hs,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hb
    | succ n =>
      intro p
      choose a ha hh using fun j : Fin (n+1) => ih j j.isLt (p+1)
      choose b hb' hg using (JetBounds.linear 0 L).bound
      refine ⟨∑ j : Fin (n+1), (n.choose j.val:ℝ)*a j*b (n-j),
        sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _)) (hb' _),
        fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv,he]
      refine (mul_le_mul_of_nonneg_right
        (norm_iteratedFDeriv_smul_le hs L.contDiff x (by simp)) (by positivity)).trans ?_
      rw [← Fin.sum_univ_eq_sum_range,sum_mul]
      apply sum_le_sum
      intro j _
      have ht := hg (n-j) 0 (by simp) x
      rw [pow_one] at ht
      have h₁ := mul_le_mul_of_nonneg_left (hh j x) (Nat.cast_nonneg (α := ℝ) (n.choose j))
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
        (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (hb' _)))
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem Roots.Valid.rapid (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (hφ : R.density C D φ) : Rapid φ := by
  obtain ⟨a,T,ha,rfl⟩ := hR.form hS h hφ
  obtain ⟨L,hL⟩ := scaled_gauss_grad T a
  exact Rapid.of_gradient hφ.2.1 (scaled_gauss_decay T ha) L hL

end Support.Lattice
end Whittle
