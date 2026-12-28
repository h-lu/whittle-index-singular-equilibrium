/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowSums

/-! # Coupling with the exact conditional Gaussian covariance -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Whittle.Fourier Finset
variable {d : ℕ} {D : Arm d} {C : Cut d} {m l : Counts d} {b : Budget}

theorem finite_bound {I : Type*} [Fintype I] (f : I → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, f i ≤ M := by
  classical
  refine ⟨1 + ∑ i, |f i|,by positivity,?_⟩
  intro i
  exact (le_abs_self _).trans ((single_le_sum (f := fun i => |f i|)
    (fun j _ => abs_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

namespace Trial

theorem row_constant (hD : D.Stochastic) :
    ∃ L : ℝ, 0 < L ∧ ∀ i a n,
      RMS (categoryLaw (D.row i a) n)
        (multivariateGaussian 0 ((n : ℝ) • catCov (D.row i a))) L := by
  choose g _ hc using fun z : State d × Bool => Proofs.categorical d _ (hD.2 z.1 z.2)
  obtain ⟨L,hL,hl⟩ := finite_bound g
  exact ⟨L,hL,fun i a n => (hc (i,a) n).mono (hl (i,a))⟩

theorem scale_normal {S : Mat d} (hs : S.PosSemidef) (r : ℝ) :
    (multivariateGaussian 0 S).map (fun z => r • z) =
      multivariateGaussian 0 (r^2 • S) := by
  apply test_eq (F := fun z => r • z) (by fun_prop)
  intro t
  rw [gaussian_test hs (F := fun z => z) measurable_id Measure.map_id,
    gaussian_cf (hs.smul (sq_nonneg r)),quad_smul,Complex.ofReal_mul,Complex.ofReal_pow]

theorem parts_normal (C : Cut d) (hD : D.Stochastic) :
    ∃ L : ℝ, 0 < L ∧ ∀ b m l c, RMS (partLaw C D b m l c)
      (multivariateGaussian 0 (sigma C D b m l c)) (L*b.t) := by
  obtain ⟨L,hL,ht⟩ := row_constant hD
  refine ⟨1+d*L,by positivity,?_⟩
  intro b m l c
  have hp := b.t_pos
  rw [part_sum C hD,sigma,← sum_gauss (row_psd C hD b m l c)]
  have he : (Fintype.card (State d) : ℝ) * (b.t*L) ≤ (1+d*L)*b.t := by
    rw [Fintype.card_fin]
    linarith
  apply RMS.mono _ he
  apply RMS.sum (by positivity)
  intro i
  let a := side C c i
  let n := groupSize m l i a
  have hm := (ht i a n).map (T := fun z => b.t • z) (by fun_prop) hp.le (by
    intro x y; rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp])
  rw [scale_normal ((hD.2 i a).cat_psd.smul (Nat.cast_nonneg n)),smul_smul,
    b.t_sq,mul_comm,← div_eq_mul_inv] at hm
  exact hm

theorem actual_normal (h : C.Singular D) (hD : D.Stochastic) :
    ∃ L : ℝ, 0 < L ∧ ∀ b m l, Feasible b m l → RMS (xiLaw C D b m l)
      (multivariateGaussian 0 (actualCov C D b m l)) (L*b.t) := by
  obtain ⟨M,hM,hm⟩ := parts_normal C hD
  refine ⟨2*(M+M),by positivity,?_⟩
  intro b m l hf
  have ht := (hm b m l false).plus (hm b m l true)
  rw [← parts_sum h hD hf,plus_gauss (sigma_psd C hD _ _ _ _) (sigma_psd C hD _ _ _ _),
    sigma_eq,sigma_eq,← combine_cov,actual_cov C D hf] at ht
  rw [mul_assoc,add_mul]
  exact ht

end Trial
end Whittle
