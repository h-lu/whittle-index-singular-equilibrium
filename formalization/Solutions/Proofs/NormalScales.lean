/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ActualNormal

/-! # Uniform estimates for Gaussian row scales -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Whittle.Fourier Finset
variable {d : ℕ} {D : Arm d} {C : Cut d} {m l : Counts d} {b : Budget}

theorem size_one (x u : V d) : 1 ≤ size x u := by
  unfold size; linarith [norm_nonneg x,norm_nonneg u]

theorem size_pos (x u : V d) : 0 < size x u := zero_lt_one.trans_le (size_one _ _)

theorem second_limit (μ : Measure (V d)) [IsGaussian μ] :
    ∃ K : ℝ, 0 < K ∧ SqBound μ id (K^2) := by
  have hi : Integrable (fun z => ‖id z‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
      IsGaussian.memLp_two_id
  have hp : 0 ≤ ∫ z, ‖id z‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨Real.sqrt ((∫ z, ‖id z‖^2 ∂μ)+1),by positivity,hi,?_⟩
  rw [Real.sq_sqrt (by positivity)]
  linarith

theorem scaled_distance {μ : Measure (V d)} [IsProbabilityMeasure μ]
    {K : ℝ} (hk : SqBound μ id (K^2)) (hK : 0 ≤ K) (r s : ℝ) :
    RMS (μ.map (fun z => r • z)) (μ.map (fun z => s • z)) (K*|r-s|) := by
  apply SqBound.rms (by fun_prop) (by fun_prop) _ (by positivity)
    (le_refl ((K*|r-s|)^2))
  simp only [SqBound,← sub_smul,norm_smul,Real.norm_eq_abs,mul_pow]
  refine ⟨hk.1.const_mul _,?_⟩
  rw [integral_const_mul,mul_comm (K^2)]
  exact mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)

theorem normal_distance {S : Mat d} (hs : S.PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 ≤ r → ∀ s : ℝ, 0 ≤ s →
      RMS (multivariateGaussian 0 (r • S)) (multivariateGaussian 0 (s • S))
        (K*|Real.sqrt r - Real.sqrt s|) := by
  obtain ⟨K,hK,hk⟩ := second_limit (multivariateGaussian 0 S)
  refine ⟨K,hK,?_⟩
  intro r hr s hs'
  have he := scaled_distance hk hK.le (Real.sqrt r) (Real.sqrt s)
  rwa [Trial.scale_normal hs,Trial.scale_normal hs,Real.sq_sqrt hr,Real.sq_sqrt hs'] at he

theorem root_difference {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    |Real.sqrt r - Real.sqrt s| ≤ (Real.sqrt s)⁻¹ * |r-s| := by
  rw [← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr hs)]
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg r))
    (abs_nonneg _)).trans
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg s)),← abs_mul,
    mul_comm,← sq_sub_sq,Real.sq_sqrt hr,Real.sq_sqrt hs.le]

namespace Trial

theorem fraction_pos (b : Budget) (m l : Counts d) (i) (a) :
    0 ≤ fraction b (m,l) i a := by unfold fraction; positivity

theorem base_scale (h : C.Singular D) (hS : D.Standard) (i : State d) :
    ∃ L : ℝ, 0 < L ∧ ∀ b m l, Feasible b m l →
      RMS (multivariateGaussian 0 (rowCov C D b m l false i))
        (multivariateGaussian 0 (C.p i • C.baseCov D i))
        (L*b.t*size (C.X b m) (C.U b m l)) := by
  obtain ⟨K,hK,hk⟩ := normal_distance (hS.1.2 i (C.high i)).cat_psd
  have hp := h.1.pos hS.1 hS.2.1 i
  refine ⟨K*(Real.sqrt (C.p i))⁻¹,by positivity,?_⟩
  intro b m l hf
  have hr := fraction_pos b m l i (C.high i)
  apply (hk _ hr _ hp.le).mono
  refine (mul_le_mul_of_nonneg_left (root_difference hr hp) hK.le).trans ?_
  rw [fraction_retained C hf,add_sub_cancel_left,abs_mul,abs_of_pos b.t_pos]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ b.t_pos.le
  unfold size
  linarith [abs_sub (C.X b m i) (C.U b m l i),abs_coord (C.X b m) i,abs_coord (C.U b m l) i]

end Trial
end Whittle
