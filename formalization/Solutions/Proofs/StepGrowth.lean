/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SmallStep

/-! # Linear-growth tests against the full hard-quota count increment -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Trial Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {ν β R A K : ℝ} {i : Branch}

theorem Trial.PN_growth (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l)
    {g : V d → ℝ} (hA : 0 ≤ A) (hg : ∀ z ∈ tangent d, |g z| ≤ A*(1+‖z‖))
    (hk : ∀ x u, 1+‖C.drift D x u‖ ≤ K*size x u) :
    |PN C D b m l g| ≤ A*(1+meanBound d)*K*size (C.X b m) (C.U b m l) := by
  let y := C.drift D (C.X b m) (C.U b m l)
  let μ := xiLaw C D b m l
  have ht := xi_centered h hD hf
  have := ht.1
  have hy : y ∈ tangent d := C.drift_mem hD (h.X_mem hf.1) _
  have hi : Integrable (fun z => 1+‖z‖) μ := atoms.integrable _ _ _
  rw [PN_law C hD]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (μ := xiLaw C D b m l)
    (atoms.integrable _ _ _) (hi.const_mul (A*(1+‖y‖))) ?_).trans ?_)
  · filter_upwards [ht.2.1] with z hz
    exact (hg _ ((tangent d).add_mem hy hz)).trans
      ((mul_le_mul_of_nonneg_left (one_add_norm_le _ _) hA).trans_eq (mul_assoc _ _ _).symm)
  have hi' : Integrable (fun z => ‖z‖) (xiLaw C D b m l) := atoms.integrable _ _ _
  rw [integral_const_mul,integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul]
  have hu := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (xi_mean h hD hf))
    (show 0 ≤ A*(1+‖y‖) by positivity)
  have hp := meanBound_pos hD.1
  refine hu.trans ?_
  rw [mul_right_comm A (1+‖y‖),mul_assoc (A*(1+meanBound d)) K]
  exact mul_le_mul_of_nonneg_left (hk _ _) (by positivity)

theorem norm_pair_size (x u : V d) : 1+‖(x,u)‖ ≤ size x u := by
  rw [Prod.norm_def,size,add_assoc]
  exact add_le_add le_rfl (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))

theorem JetBounds.zero_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : ℝ → E → ℝ} (H : JetBounds R k f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x, |f β x| ≤ A*(1+‖x‖)^k := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using H.bound 0

namespace Support.BranchData

theorem smooth_info (H : BranchData C D ν i) (β : ℝ) (x : V d) (hx : x ∈ tangent d) :
    let g := C.bias D ν β i
    g x = g (C.proj D x) ∧ C.projectedSmooth D g x = C.smooth D g x ∧
      Integrable (fun z => g (x+z)) (C.noise D) := by
  have hf := H.bias_factor β
  refine ⟨hf x hx,hf.projected_eq H.2.1 H.1.1 hx,?_⟩
  obtain ⟨A,hA,ha⟩ := H.bias_profile.window (show 0 < |β|+1 by positivity)
  have he := ha β (le_add_of_nonneg_right zero_le_one)
  have hi : Integrable (fun z => 1+‖z‖) (C.noise D) :=
    (integrable_const _).add IsGaussian.integrable_id.norm
  have hg : Integrable (fun z => C.bias D ν β i (C.proj D (x+z))) (C.noise D) := by
    refine (hi.const_mul (A*(1+‖x‖))).mono'
      (he.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,mul_assoc A]
    exact (he.bound _).trans (mul_le_mul_of_nonneg_left
      (by rw [pow_one]; exact one_add_norm_le _ _) hA)
  exact hg.congr ((H.2.1.centered H.1.1).2.1.mono fun z hz =>
    (hf (x+z) ((tangent d).add_mem hx hz)).symm)

end Support.BranchData
end Whittle
