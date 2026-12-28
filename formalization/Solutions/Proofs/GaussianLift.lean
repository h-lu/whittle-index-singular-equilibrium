/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Linear lifts and change of variables for observable Gaussian shifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open scoped ContDiff
open MatrixOrder
variable {d : ℕ}

namespace Gaussian

def weight (u z : V d) := exp (⟪z,u⟫ - ‖u‖^2/2)

theorem weight_pos (u z : V d) : 0 < weight u z := exp_pos _

theorem weight_cont (u : V d) : Continuous (weight u) := by
  unfold weight
  fun_prop

theorem weight_ratio (u z : V d) : weight u z = ratio u.ofLp z.ofLp := by
  rw [weight,ratio,← dot_inner,dot,EuclideanSpace.real_norm_sq_eq,Finset.sum_div,
    ← Finset.sum_sub_distrib]

theorem normal_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V d → E)
    (hf : Continuous f) :
    (∫ z, f z ∂stdGaussian (V d)) = ∫ z, f (vec z) ∂γ (State d) := by
  rw [← map_pi_eq_stdGaussian]
  exact integral_map vec_continuous.aemeasurable hf.aestronglyMeasurable

theorem shift_integral (u : V d) {f : V d → ℝ} (hf : Continuous f) :
    (∫ z, weight u z * f z ∂stdGaussian (V d)) =
      ∫ z, f (u+z) ∂stdGaussian (V d) := by
  rw [normal_integral (fun z => weight u z * f z) ((weight_cont u).mul hf),
    normal_integral (fun z => f (u+z)) (hf.comp (show Continuous (fun z => u+z) from by fun_prop))]
  simp_rw [weight_ratio,ofLp_vec]
  exact ratio_integration u.ofLp (fun z => f (vec z))

def prefactor (L : V d →L[ℝ] V d) (x : V d) := exp (-(‖L x‖^2/2))

theorem prefactor_smooth (L : V d →L[ℝ] V d) : ContDiff ℝ ∞ (prefactor L) := by
  have hh : ContDiff ℝ ∞ (fun x => ‖L x‖^2) := ContDiff.norm_sq (𝕜 := ℝ) L.contDiff
  exact ((hh.div_const 2).neg).exp

theorem weight_factor (L : V d →L[ℝ] V d) (u z : V d) :
    weight (L u) z = prefactor L u * exp (score L z u) := by
  rw [weight,prefactor,← Real.exp_add,sub_eq_neg_add]
  rfl

end Gaussian

namespace Cut
variable {C : Cut d} {D : Arm d}

def sample (C : Cut d) (D : Arm d) : V d →L[ℝ] V d :=
  (linear (CFC.sqrt (C.cov D))).toContinuousLinearMap

theorem sample_law (C : Cut d) (D : Arm d) :
    (stdGaussian (V d)).map (C.sample D) = C.noise D := (gaussian_map _).symm

theorem sample_tangent (h : C.Singular D) (hD : D.Stochastic) (z : V d) :
    C.sample D z ∈ tangent d := by
  have hp : C.sample D z ∈ (linear (CFC.sqrt (C.cov D))).range := ⟨z,rfl⟩
  rw [← sqrt_range (h.cov_psd hD)] at hp
  obtain ⟨y,hy⟩ := hp
  exact hy ▸ C.cov_mem hD y

def Lifts (C : Cut d) (D : Arm d) (L : V d →L[ℝ] V d) :=
  ∀ x, C.proj D (C.sample D (L x)) = C.proj D x

theorem Rank.lift (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic) :
    ∃ L : V d →L[ℝ] V d, C.Lifts D L := by
  let T := (C.proj D).toLinearMap.comp (C.sample D).toLinearMap
  have ht : ∀ x, C.proj D x ∈ T.range := by
    intro x
    obtain ⟨y,hy⟩ := hr _ (C.proj_mem D x)
    have hp : linear (C.cov D) y ∈ (linear (CFC.sqrt (C.cov D))).range := by
      rw [← sqrt_range (h.cov_psd hD)]
      exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := hp
    exact ⟨z,(congrArg (C.proj D) hz).trans hy⟩
  let P := (C.proj D).toLinearMap.codRestrict T.range ht
  obtain ⟨U,hu⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨v,w,hw⟩
      exact ⟨w,Subtype.ext hw⟩))
  refine ⟨(U.comp P).toContinuousLinearMap,fun x => ?_⟩
  have he := congrArg Subtype.val (LinearMap.congr_fun hu (P x))
  exact he

end Cut
end Whittle
