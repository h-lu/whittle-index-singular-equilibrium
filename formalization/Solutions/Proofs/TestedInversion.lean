/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProductGap

/-! # Uniform tested inversion on retained outputs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice
open Grid
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ f g p : V k → ℝ}
    {A B K M t : ℝ}

theorem TestShape.mass_gap (hg : TestShape g p B K) (z : V k) (r : ℝ)
    (he : |r-f z| * (1+‖z‖)^(k+2) ≤ M) :
    |r*g z - f z*g z| ≤ M*B * wt z := by
  rw [← sub_mul,abs_mul,wt,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg.bound z)
    (abs_nonneg _)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hg.nonneg)
  rw [pow_succ (1+‖z‖) (k+1)]
  exact le_of_eq (by ring)

theorem Roots.Valid.tested (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) (hr : C.Rank D)
    (hp : R.density C D φ) (hK : 0 ≤ K) :
    ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 ≤ M ∧ ∀ b m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      b.t * size x u ≤ ε → ∀ g p B, TestShape g p B K →
        |(∫ y, g (R.coordinates y) ∂partLaw C D b m l false) -
          ∫ z, baseDensity C D R φ x u b.t z * g z| ≤ M*b.t^2*B*size x u^s := by
  obtain ⟨ε,A,M,s,he,hA,hM,hh⟩ := hR.weighted hS h hr hp
  have hf := factor_pos k hK
  have hi := integralBound_pos k
  have hc := TestShape.cellFactor_pos k hA
  refine ⟨ε,(M+TestShape.cellFactor k A*factor k K)*integralBound k,s,he,by positivity,?_⟩
  intro b m l hm
  dsimp only
  intro ht g p B hg
  let x := C.X b m
  let u := C.U b m l
  let a := R.shift C D b m l
  let f := baseDensity C D R φ x u b.t
  have hB := hg.nonneg
  obtain ⟨he',hz⟩ := hh b m l hm ht
  obtain ⟨W,hW,hw⟩ := wt_sum a b.t_pos b.t_le_one
  obtain ⟨F,hF,_⟩ := (hW.mul (amp k A * B)).dominated b.t_pos (hg.test_bound he')
  have h₁ := ((hR.mass_sum hS h b m l g).sub hF).abs_bound
    (hW.mul (M*b.t^2*size x u^s * B)) b.t_pos
    (fun n => hg.mass_gap _ _ (hz (node a b.t n) ⟨n,rfl⟩))
  have h₂ := convex_error hF (hg.test_int he') (hR.dim_pos hS h) b.t_pos b.t_le_one
    hg.lip hg.convex (mul_nonneg hc hB) (fun z w hw => hg.cell_gap he' b.t_le_one z hw)
  have hs := one_le_pow₀ (size_one x u) (n := s)
  have hs' := size_pos x u
  refine (abs_sub_le _ F _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ M*b.t^2*size x u^s * B by positivity)
  have h₄ := le_mul_of_one_le_right (show 0 ≤ TestShape.cellFactor k A*B*
    (factor k K*b.t^2*integralBound k) by positivity) hs
  unfold x u at h₃ h₄
  linarith only [h₃,h₄]

end Support.Lattice
end Whittle
