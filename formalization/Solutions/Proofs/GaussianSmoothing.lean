/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PoissonEquation
public import Solutions.Proofs.QuadraticIntegral

/-! # Gaussian smoothing for projected tests of linear growth -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {M : ℝ}

theorem Rank.source_lift (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : V d, ∃ u : State d → ℝ,
      C.proj D (sourceMap (C.cov D) u) = C.proj D x ∧ ‖u‖ ≤ K*‖x‖ := by
  let T := (C.proj D).toLinearMap.comp (sourceMap (C.cov D))
  obtain ⟨K,hK,hb⟩ := bounded_lift T
  refine ⟨K,hK,?_⟩
  intro x
  obtain ⟨y,hy⟩ := hr _ (C.proj_mem D x)
  have hm : linear (C.cov D) y ∈ (sourceMap (C.cov D)).range := by
    rw [sourceRange (h.cov_psd hD)]
    exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := hm
  obtain ⟨z,hz,hn⟩ := hb _ (show C.proj D x ∈ T.range from
    ⟨u,(congrArg (C.proj D) hu).trans hy⟩)
  exact ⟨z,hz,hn.trans (mul_le_mul_of_nonneg_left (C.norm_proj D _) hK)⟩

theorem source_test (C : Cut d) (D : Arm d) (g : V d → ℝ) (hc : Continuous g) (x : V d) :
    (∫ z, g (x + z) ∂C.noise D) =
      ∫ z, g (x + sourceMap (C.cov D) z) ∂γ (State d) := by
  rw [noise,← sourceLaw]
  exact integral_map (sourceMap _).continuous_of_finiteDimensional.measurable.aemeasurable
    (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable

theorem smooth_estimate (C : Cut d) (D : Arm d) (hM : 0 ≤ M) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ g : V d → ℝ, Continuous g → (∀ x, |g x| ≤ M*(1+‖x‖)) →
      ∀ x y : V d, ∀ u : State d → ℝ, ‖u‖ ≤ 1 →
      (∀ z, g (x+z) = g (y + sourceMap (C.cov D) u + z)) →
      |(∫ z, g (x+z) ∂C.noise D) - ∫ z, g (y+z) ∂C.noise D| ≤ J * (1+‖y‖) * ‖u‖ := by
  let T := sourceMap (C.cov D)
  let w := fun z => 1 + ‖T z‖
  let η := γ (State d)
  have hi : MemLp id 2 (η.map T) := by
    change MemLp id 2 ((γ _).map (sourceMap _))
    rw [γ,sourceLaw]
    exact IsGaussian.memLp_two_id
  have hw : MemLp w 2 η :=
    (memLp_const (1 : ℝ)).add (hi.comp_of_map T.continuous_of_finiteDimensional.measurable.aemeasurable).norm
  let J := Real.sqrt (∫ z, (w z)^2 ∂η)
  refine ⟨Real.sqrt (Real.exp (Fintype.card (State d)) * Fintype.card (State d)) * (M*J),
    by unfold J; positivity,?_⟩
  intro g hc hg x y u hu he
  let F := fun z => g (y + T z)
  let B := M*(1+‖y‖)
  have hb : 0 ≤ B := by unfold B; positivity
  have ht (z) : ‖F z‖ ≤ B*w z := by
    rw [Real.norm_eq_abs]
    refine (hg _).trans ?_
    unfold B w
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [norm_add_le y (T z),norm_nonneg y,norm_nonneg (T z)]) hM
  have hf : MemLp F 2 η := (hw.const_mul B).mono'
    (hc.comp (continuous_const.add T.continuous_of_finiteDimensional)).aestronglyMeasurable
    (ae_of_all _ ht)
  have hv : (∫ z, (F z)^2 ∂η) ≤ (B*J)^2 := by
    rw [mul_pow,show J^2 = ∫ z, (w z)^2 ∂η from
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),← integral_const_mul]
    apply integral_mono ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
      (((memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw).const_mul _)
    intro z
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (ht z) 2
  rw [C.source_test D g hc x,C.source_test D g hc y]
  have ha (z) : g (x + T z) = F (u + z) := by
    unfold F
    rw [he,map_add,add_assoc]
  change |(∫ z, g (x + T z) ∂η) - ∫ z, F z ∂η| ≤ _
  simp_rw [ha]
  exact (translate_le u hu hf (by unfold J; positivity) hv).trans_eq (by unfold B; ring)

end Cut
end Whittle
