/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleContraction

/-! # Uniform decay of projected deviations and preservation of invariant means -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R M a K B b : ℝ} {i : Branch}
    {g : ℝ → V d → ℝ} {W : ℝ → V d → ℝ} {φ : V d → ℝ}

theorem Profile.kernel_mean (F : C.Profile D k g) (H : BranchData C D ν i) (β : ℝ) :
    (∫ y, C.Ykernel D ν β i (g β) y ∂projectedLaw C D ν β i) =
      ∫ y, g β y ∂projectedLaw C D ν β i := by
  have h := H.invariant β
  have := h.1
  have hj := F.stationary_int H β
  have he : Integrable (g β)
      (((projectedLaw C D ν β i).prod (C.noise D)).map (C.visibleStep D ν β i)) := by
    change Integrable _ (C.visibleEvolution D ν β i _)
    rwa [h.fixed]
  have hm := (H.step_cont β).aemeasurable (μ := (projectedLaw C D ν β i).prod (C.noise D))
  have hi := (integrable_map_measure he.aestronglyMeasurable hm).mp he
  simp only [Function.comp_def] at hi
  have hh := integral_map hm he.aestronglyMeasurable
  rw [integral_prod _ hi,show ((projectedLaw C D ν β i).prod (C.noise D)).map
    (C.visibleStep D ν β i) = _ from h.fixed] at hh
  refine (integral_congr_ae ?_).trans hh.symm
  filter_upwards [h.2.1] with y hy
  simp only [visibleStep,proj_self hy,Ykernel]

theorem Profile.iterate_mean (F : C.Profile D k g) (H : BranchData C D ν i) (β : ℝ) (n : ℕ) :
    (∫ y, (C.Ykernel D ν β i)^[n] (g β) y ∂projectedLaw C D ν β i) =
      ∫ y, g β y ∂projectedLaw C D ν β i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ((F.iterate H n).kernel_mean H β).trans ih

namespace WindowDrift
variable (T : C.WindowDrift D ν R i W φ M a)
include T

theorem oscillation (H : BranchData C D ν i) (hR : 0 < R)
    (F : C.Profile D (growth i) g) :
    ∃ B K r : ℝ, 1 ≤ B ∧ 0 ≤ K ∧ 0 < r ∧ r < 1 ∧
      ∀ β, |β| ≤ R → ∀ n : ℕ, ∃ b, C.Weighted D (W β) B (K*r^n) b
        ((C.Ykernel D ν β i)^[n] (g β)) := by
  obtain ⟨B,r,hB,hr,hr',ht⟩ := T.contraction (k := growth i) H hR
  obtain ⟨A,hA,ha⟩ := F.window hR
  have hM := T.pos
  refine ⟨B,A*M,r,hB,by positivity,hr,hr',?_⟩
  intro β hβ n
  induction n with
  | zero =>
    refine ⟨0,fun x hx => ?_⟩
    rw [Function.iterate_zero_apply,sub_zero,pow_zero,mul_one,mul_assoc]
    exact ((ha _ hβ).bound x).trans (mul_le_mul_of_nonneg_left
      ((T.lower β hβ x hx).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (zero_le_one.trans hB)) hM.le)) hA)
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact ht _ hβ _ b (by positivity) _ (F.iterate H n) hb

theorem mean_bound (H : BranchData C D ν i) (hβ : |β| ≤ R) (F : C.Profile D k g)
    (hK : 0 ≤ K) (ht : C.Weighted D (W β) B K b (g β)) :
    |(∫ y, g β y ∂projectedLaw C D ν β i) - b| ≤
      K * (B + M * ∫ y, (1+‖y‖)^(growth i) ∂projectedLaw C D ν β i) := by
  have hi := H.invariant β
  have := hi.1
  have hj := F.stationary_int H β
  obtain ⟨_,_,hc,_,hh⟩ := H.tails (show 0 < |β|+1 by positivity)
  have hm := ((hh β (le_add_of_nonneg_right zero_le_one)).polynomial hc (growth i)).1
  let μ := projectedLaw C D ν β i
  have hv : Integrable (fun y => K*(B+M*(1+‖y‖)^(growth i))) μ :=
    ((integrable_const _).add (hm.const_mul _)).const_mul _
  have he : (∫ y, g β y - b ∂μ) = (∫ y, g β y ∂μ) - b := by
    rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [← he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hj.sub (integrable_const _)).norm hv ?_).trans_eq ?_)
  · filter_upwards [hi.2.1] with y hy
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    have hy' := visible_mem hy
    have hb := ht y hy'
    rw [proj_self hy] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (T.upper β hβ _ hy')) hK)
  · rw [integral_const_mul,integral_add (integrable_const _) (hm.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]

end WindowDrift
end Cut
end Whittle
