/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BranchGrowth

/-! # Polynomial tests under the observable transition -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian Support
open Real (exp)
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch}
    {f g : ℝ → V d → ℝ}

theorem polynomial_test {E : Type} [NormedAddCommGroup E] {h : V d → E} {M : ℝ}
    (hc : Continuous h) (hM : 0 ≤ M) (hb : ∀ x, ‖h x‖ ≤ M*(1+‖x‖)^k)
    (μ : Measure (V d)) [IsGaussian μ] : Test μ h :=
  Test.of_growth hc fun x => (hb x).trans
    (mul_le_mul_of_nonneg_left (poly_exp _ (norm_nonneg _) _) hM)

namespace Cut

theorem nextY_mem (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (y z : V d) :
    C.nextY D ν β i y z ∈ C.visible D :=
  (C.visible D).add_mem (C.mean_mem D ν β i y) (C.proj_mem D z)

theorem nextY_proj (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (y z : V d) :
    C.nextY D ν β i y z = C.proj D (C.projectedMean D ν β i y+z) := by
  rw [nextY,map_add,proj_self (C.mean_mem D ν β i y)]

theorem Ykernel_smooth (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (g : V d → ℝ) (y : V d) :
    C.Ykernel D ν β i g y = C.projectedSmooth D g (C.projectedMean D ν β i y) := by
  simp only [Ykernel,nextY_proj,projected_formula]

namespace Profile
variable (H : C.Profile D k f)
include H

theorem add (G : C.Profile D k g) : C.Profile D k (fun β x => f β x + g β x) := by
  refine ⟨H.cont.add G.cont,?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := H.growth R hR
  obtain ⟨B,hB,hb⟩ := G.growth R hR
  refine ⟨A+B,by positivity,fun β hβ x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha _ hβ _ hx) (hb _ hβ _ hx))

theorem shift (β : ℝ) (m : V d) :
    Test (C.noise D) (fun z => f β (C.proj D (m+z))) := by
  obtain ⟨A,hA,hs⟩ := H.window (show 0 < |β|+1 by positivity)
  have he := hs β (le_add_of_nonneg_right zero_le_one)
  refine polynomial_test (k := k) (M := A*(1+‖m‖)^k)
    (he.cont.comp (continuous_const.add continuous_id)) (by positivity) (fun z => ?_) _
  rw [Real.norm_eq_abs,mul_assoc,← mul_pow]
  refine (he.bound _).trans ?_
  have hn := norm_add_le m z
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simp only [Pi.add_apply,id_eq]; linarith only [hn,mul_nonneg (norm_nonneg m) (norm_nonneg z)]) k) hA

theorem next_int (ν β : ℝ) (i : Branch) (y : V d) :
    Integrable (fun z => f β (C.nextY D ν β i y z)) (C.noise D) := by
  simp only [nextY_proj]
  exact (H.shift _ _).integrable

theorem shift_joint {L : V d →L[ℝ] V d} (hL : C.Lifts D L) :
    Continuous (fun p : ℝ × V d => C.projectedSmooth D (f p.1) p.2) := by
  have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V d) ℝ 0).continuous.comp
    (H.joint hL 0)
  simpa only [Function.comp_def,ContinuousMultilinearMap.apply_apply,iteratedFDeriv_zero_apply] using he

theorem kernel (B : BranchData C D ν i) :
    C.Profile D k (fun β => C.Ykernel D ν β i (f β)) := by
  obtain ⟨L,hL⟩ := B.2.2.1.lift B.2.1 B.1.1
  constructor
  · simp only [Ykernel_smooth]
    exact (H.shift_joint hL).comp (continuous_fst.prodMk B.mean_cont)
  intro R hR
  obtain ⟨P,hP,hb⟩ := B.mean_bound hR
  obtain ⟨A,hA,ha⟩ := H.derivative_bound hL hR 0
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at ha
  refine ⟨A*P^k,by positivity,fun β hβ y hy => ?_⟩
  rw [Ykernel_smooth,mul_assoc,← mul_pow]
  exact (ha _ hβ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (hb β hβ y hy) k) hA)

theorem iterate (B : BranchData C D ν i) (n : ℕ) :
    C.Profile D k (fun β => (C.Ykernel D ν β i)^[n] (f β)) := by
  induction n with
  | zero => exact H
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.kernel B

end Profile
end Cut
end Whittle
