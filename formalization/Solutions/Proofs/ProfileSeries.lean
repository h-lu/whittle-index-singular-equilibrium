/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProfileKernel

/-! # Locally uniform geometric series under the projected transition -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Metric
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch}
    {x y : V d} {f : ℝ → V d → ℕ → ℝ}

namespace Cut

theorem next_power_int (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (k : ℕ) (y : V d) :
    Integrable (fun z => (1+‖C.nextY D ν β i y z‖)^k) (C.noise D) := by
  let m := C.projectedMean D ν β i y
  have he : Continuous (C.nextY D ν β i y) := continuous_const.add (C.proj D).continuous
  apply (polynomial_test (k := k) (M := (1+‖m‖)^k)
    ((continuous_const.add he.norm).pow k) (by positivity) _ (C.noise D)).integrable
  intro z
  change ‖(1+‖C.nextY D ν β i y z‖)^k‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity),← mul_pow,nextY_proj]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h := (C.norm_proj D (m+z)).trans (norm_add_le m z)
  change 1+‖C.proj D (m+z)‖ ≤ _
  linarith only [h,mul_nonneg (norm_nonneg m) (norm_nonneg z)]

structure SeriesProfile (C : Cut d) (D : Arm d) (k : ℕ) (f : ℝ → V d → ℕ → ℝ) : Prop where
  term : ∀ n, C.Profile D k (fun β y => f β y n)
  bound : ∀ R : ℝ, 0 < R → ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ r < 1 ∧
    ∀ β, |β| ≤ R → ∀ y ∈ C.visible D, ∀ n, |f β y n| ≤ A*r^n*(1+‖y‖)^k

namespace SeriesProfile
variable (H : C.SeriesProfile D k f)
include H

theorem summable (β : ℝ) (hy : y ∈ C.visible D) : Summable (f β y) := by
  obtain ⟨A,r,_,hr,hr',hb⟩ := H.bound _ (show 0 < |β|+1 by positivity)
  have hh := hb β (le_add_of_nonneg_right zero_le_one) _ hy
  exact (((summable_geometric_of_lt_one hr.le hr').mul_left A).mul_right ((1+‖y‖)^k)).of_norm_bounded
    (fun n => (Real.norm_eq_abs _).trans_le (hh n))

theorem joint : Continuous (fun p : ℝ × V d => ∑' n, f p.1 (C.proj D p.2) n) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R := ‖p‖+1
  let S := ball (0 : ℝ × V d) R
  have hs : S ∈ 𝓝 p := isOpen_ball.mem_nhds (by
    simp only [mem_ball,dist_zero_right,R]; linarith)
  obtain ⟨A,r,hA,hr,hr',hb⟩ := H.bound R (by unfold R; positivity)
  refine ContinuousOn.continuousAt ?_ hs
  refine continuousOn_tsum (f := fun n (q : ℝ × V d) => f q.1 (C.proj D q.2) n)
    (fun n => (H.term n).cont.continuousOn)
    (((summable_geometric_of_lt_one hr.le hr').mul_left A).mul_right ((1+R)^k)) ?_
  intro n q hq
  have ht : ‖q‖ ≤ R := by simpa only [dist_zero_right] using (mem_ball.mp hq).le
  have he : |q.1| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((norm_fst_le q).trans ht)
  rw [Real.norm_eq_abs]
  exact (hb q.1 he _ (C.proj_mem D _) n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((C.norm_proj D _).trans
      ((norm_snd_le q).trans ht))) k) (by positivity))

theorem profile : C.Profile D k (fun β y => ∑' n, f β y n) := by
  refine ⟨H.joint,?_⟩
  intro R hR
  obtain ⟨A,r,hA,hr,hr',hb⟩ := H.bound R hR
  refine ⟨A*(1-r)⁻¹,mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)),?_⟩
  intro β hβ y hy
  rw [← Real.norm_eq_abs]
  have hs := (H.summable β hy).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun n =>
    (Real.norm_eq_abs _).trans_le (hb β hβ y hy n))
    (((summable_geometric_of_lt_one hr.le hr').mul_left A).mul_right ((1+‖y‖)^k))).trans_eq ?_)
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hr.le hr']

theorem kernel (ν β : ℝ) (i : Branch) (y : V d) :
    C.Ykernel D ν β i (fun x => ∑' n, f β x n) y =
      ∑' n, C.Ykernel D ν β i (fun x => f β x n) y := by
  obtain ⟨A,r,_,hr,hr',hb⟩ := H.bound _ (show 0 < |β|+1 by positivity)
  have hh := hb β (le_add_of_nonneg_right zero_le_one)
  let g := fun z => (1+‖C.nextY D ν β i y z‖)^k
  have hg : Integrable g (C.noise D) := C.next_power_int D ν β i k y
  have hi (n) := (H.term n).next_int ν β i y
  unfold Ykernel
  refine (integral_tsum_of_summable_integral_norm hi ?_).symm
  apply (((summable_geometric_of_lt_one hr.le hr').mul_left A).mul_right
    (∫ z, g z ∂C.noise D)).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← integral_const_mul]
  exact integral_mono (hi n).norm (hg.const_mul _)
    (fun z => (Real.norm_eq_abs _).trans_le (hh _ (C.nextY_mem D ν β i y z) n))

end SeriesProfile
end Cut
end Whittle
