/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NormalScales

/-! # Unchanged arms and the Gaussian with added switching covariance -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset

theorem Support.RMS.refl {d : ℕ} (μ : Measure (V d)) [IsProbabilityMeasure μ] :
    RMS μ μ 0 := by
  have h : SqBound μ (fun z => id z - id z) 0 := by simp [SqBound]
  simpa using SqBound.rms measurable_id measurable_id h (le_refl 0) (by norm_num)

namespace Trial
variable {d : ℕ} {D : Arm d} {C : Cut d}

theorem retained (h : C.Singular D) (hS : D.Standard) :
    ∃ M : ℝ, 0 < M ∧ ∀ b m l, Feasible b m l → RMS (partLaw C D b m l false)
      (C.noise D) (M*b.t*size (C.X b m) (C.U b m l)) := by
  choose g _ hg using base_scale h hS
  obtain ⟨K,hK,hk⟩ := finite_bound g
  obtain ⟨L,hL,hl⟩ := parts_normal C hS.1
  refine ⟨2*(L + d*K),by positivity,?_⟩
  intro b m l hf
  let A := size (C.X b m) (C.U b m l)
  have hA : 0 < A := size_pos _ _
  have ht := b.t_pos
  have hr (i) : (C.p i • C.baseCov D i).PosSemidef :=
    (hS.1.2 i _).cat_psd.smul (h.1.simplex.1 _)
  have hx := RMS.sum (show 0 ≤ K*b.t*A by positivity) (fun i =>
    (hg i b m l hf).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk i) ht.le) hA.le))
  rw [sum_gauss (row_psd C hS.1 b m l false),sum_gauss hr,Fintype.card_fin] at hx
  refine ((hl b m l false).trans hx).mono ?_
  change 2*(L*b.t+d*(K*b.t*A)) ≤ 2*(L+d*K)*b.t*A
  nlinarith only [le_mul_of_one_le_right (mul_pos hL ht).le
    (show 1 ≤ A from size_one _ _)]

def enlarged (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) :=
  C.cov D + sigma C D b m l true

theorem enlarged_psd (h : C.Singular D) (hD : D.Stochastic) (b : Budget) (m l : Counts d) :
    (enlarged C D b m l).PosSemidef :=
  (h.cov_psd hD).add (sigma_psd C hD _ _ _ _)

theorem enlarge (h : C.Singular D) (hS : D.Standard) :
    ∃ M : ℝ, 0 < M ∧ ∀ b m l, Feasible b m l → RMS (xiLaw C D b m l)
      (multivariateGaussian 0 (enlarged C D b m l)) (M*b.t*size (C.X b m) (C.U b m l)) := by
  obtain ⟨K,hK,hk⟩ := retained h hS
  obtain ⟨L,hL,hl⟩ := parts_normal C hS.1
  refine ⟨2*(K+L),by positivity,?_⟩
  intro b m l hf
  have ht := (hk b m l hf).plus (hl b m l true)
  rw [← parts_sum h hS.1 hf,Cut.noise,plus_gauss (h.cov_psd hS.1)
    (sigma_psd _ hS.1 _ _ _ _)] at ht
  refine ht.mono ?_
  nlinarith only [le_mul_of_one_le_right (mul_pos hL b.t_pos).le
    (size_one (C.X b m) (C.U b m l))]

end Trial
end Whittle
