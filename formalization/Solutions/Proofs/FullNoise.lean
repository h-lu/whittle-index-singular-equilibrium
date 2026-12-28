/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Retained
public import Solutions.Proofs.StepDistance

/-! # The full noise coupling without any rank assumption -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Trial
variable {d : ℕ} {D : Arm d} {C : Cut d}

theorem fraction_small (C : Cut d) (b : Budget) (m l : Counts d) (i) :
    fraction b (m,l) i (!C.high i) ≤ b.t * size (C.X b m) (C.U b m l) := by
  rw [fraction_switched]
  apply mul_le_mul_of_nonneg_left _ b.t_pos.le
  exact ((le_abs_self _).trans (abs_coord (C.U b m l) i)).trans
    (le_add_of_nonneg_left (by positivity))

theorem change_scale (C : Cut d) (hD : D.Stochastic) (i : State d) :
    ∃ K : ℝ, 0 < K ∧ ∀ b m l,
      RMS (multivariateGaussian 0 (rowCov C D b m l true i))
        (multivariateGaussian 0 0)
        (K*Real.sqrt b.t*size (C.X b m) (C.U b m l)) := by
  obtain ⟨K,hK,hk⟩ := normal_distance (hD.2 i (!C.high i)).cat_psd
  refine ⟨K,hK,?_⟩
  intro b m l
  have he := hk _ (fraction_pos b m l i (!C.high i)) 0 le_rfl
  rw [zero_smul,Real.sqrt_zero,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  apply he.mono
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (fraction_small C b m l i)).trans ?_) hK.le
  rw [Real.sqrt_mul b.t_pos.le]
  have ha := size_one (C.X b m) (C.U b m l)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans ha,by nlinarith⟩) (Real.sqrt_nonneg _)

theorem full (h : C.Singular D) (hS : D.Standard) :
    ∃ M : ℝ, 0 < M ∧ ∀ b m l, Feasible b m l → RMS (xiLaw C D b m l)
      (C.noise D) (M*Real.sqrt b.t*size (C.X b m) (C.U b m l)) := by
  choose g _ hg using change_scale C hS.1
  obtain ⟨K,hK,hk⟩ := finite_bound g
  obtain ⟨L,hL,hl⟩ := enlarge h hS
  refine ⟨2*(L + 2*(d*K)),by positivity,?_⟩
  intro b m l hf
  let A := size (C.X b m) (C.U b m l)
  have hA : 0 < A := size_pos _ _
  have hx := RMS.sum (show 0 ≤ K*Real.sqrt b.t*A by positivity) (fun i =>
    (hg i b m l).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk i) (Real.sqrt_nonneg _)) hA.le))
  rw [sum_gauss (row_psd C hS.1 b m l true),
    sum_gauss (S := fun _ : State d => (0 : Mat d)) (fun _ => Matrix.PosSemidef.zero),
    sum_const_zero,Fintype.card_fin] at hx
  have he := (RMS.refl (multivariateGaussian 0 (C.cov D))).plus hx
  rw [plus_gauss (h.cov_psd hS.1) (Matrix.posSemidef_sum _ (fun i _ => row_psd C hS.1 b m l true i)),
    plus_gauss (h.cov_psd hS.1) Matrix.PosSemidef.zero,add_zero] at he
  refine ((hl b m l hf).trans he).mono ?_
  have ht := Real.le_sqrt_of_sq_le
    (show b.t^2 ≤ b.t by nlinarith [b.t_pos,b.t_le_one])
  change 2*(L*b.t*A+2*(0+d*(K*Real.sqrt b.t*A))) ≤ _
  exact le_of_sub_nonneg (by
    change 0 ≤ 2*(L+2*(d*K))*Real.sqrt b.t*A - _
    linarith only [mul_nonneg (mul_pos hL hA).le (sub_nonneg.mpr ht)])

end Trial
end Whittle
