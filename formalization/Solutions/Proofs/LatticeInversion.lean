/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TransformNodes

/-! # Uniform local inversion of the retained triangular array -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice
open Real (exp)
open scoped FourierTransform

theorem Support.Lattice.transform_error {k : ℕ} {f g : V k → ℂ} {A : ℝ} {q : V k → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hi : Integrable q)
    (he : ∀ s, ‖f s-g s‖ ≤ A*q s) (z : V k) :
    ‖𝓕 f z - 𝓕 g z‖ ≤ A*(∫ s, q s) := by
  rw [transform,transform,← integral_sub (weighted_int hf z) (weighted_int hg z),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((weighted_int hf z).sub (weighted_int hg z)).norm (hi.const_mul _) fun s => ?_)
  rw [← mul_sub,norm_mul,harmonic_norm,one_mul]
  exact he s

theorem Proofs.inversion : InversionGoal := by
  intro d D C hS h _ k R hR φ hφ
  obtain ⟨c,ε,hc,he,hf⟩ := hR.approx hS h
  obtain ⟨M,hM,ha⟩ := Terms.second_bound R C D
  let q := fun s : V k => (1+‖s‖)^15*exp (-c*‖s‖^2)
  let B := 200*R.majorConst^3*(∫ s, q s)
  refine ⟨ε,max M B,3,he,hM.trans_le (le_max_left _ _),?_⟩
  intro b m l hm
  dsimp only
  intro ht
  let x := C.X b m
  let u := C.U b m l
  refine ⟨Terms.second R C D (x-u),fun j w => (ha x u j w).trans ?_,?_⟩
  · exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (size_one _ _) (by decide))
      (sq_nonneg _) (hM.le.trans (le_max_left _ _))
  intro z hz
  obtain ⟨hi,hg⟩ := hR.approx_node hS h hφ b.t x u
  have hu := transform_error (R.retained_int hS C b m l) hi (int_gauss_pow hc k 15)
    (hf b m l hm ht) z
  rw [hR.retained_node hS h b m l hz,hg,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hu
  have hp := b.t_pos
  have hs := size_pos x u
  rw [sub_sub,sub_sub,← add_assoc]
  refine hu.trans (le_trans (b := B*b.t^3*size x u^3) ?_ ?_)
  · unfold B q x u
    exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end Whittle
