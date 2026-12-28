/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SmoothDifferences

/-! # Quadratic Bellman error along a support-preserving feasible displacement -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K L : ℝ} {x u w : V d}

theorem face_move (hu : u ∈ C.actions β x) (hw : w ∈ C.actions β x)
    (hz : ∀ i, u i = 0 → w i = 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ u - a • (w-u) ∈ C.actions β x := by
  have hp (i) : ∀ᶠ a : ℝ in 𝓝 0, 0 ≤ (u - a • (w-u)) i := by
    rcases (hu.1 i).eq_or_lt with he|he
    · exact Eventually.of_forall fun _ => by simp [he.symm,hz i he.symm]
    have ht : Tendsto (fun a : ℝ => (u - a • (w-u)) i) (𝓝 0) (𝓝 (u i)) := by
      simpa [Function.comp_def] using ((coord_continuous i).comp (show Continuous (fun a : ℝ => u - a • (w-u))
        from by fun_prop)).tendsto 0
    exact (ht.eventually (lt_mem_nhds he)).mono fun _ h => le_of_lt h
  have ht := (eventually_all.mpr hp).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨a,ha,h₁,h₂⟩ := (ht.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨a,h₁,h₂,ha,by rw [dot_sub,dot_smul,dot_sub,hu.2,hw.2,sub_self,mul_zero,sub_zero]⟩

theorem drift_sub_action (C : Cut d) (D : Arm d) (x u w : V d) (a : ℝ) :
    C.drift D x (u-a • w) = C.drift D x u - a • C.B D w := by
  rw [drift,drift,map_sub,map_smul,add_sub_assoc]

theorem Candidate.face (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d)
    (hu : u ∈ C.minimizers D ν β x) (hw : w ∈ C.actions β x)
    (hz : ∀ i, u i = 0 → w i = 0)
    (hl : ∀ x ∈ tangent d, ∀ y ∈ tangent d, ∀ z ∈ tangent d,
      let g := C.smooth D (C.v D ν β)
      |(g x - g (x-z)) - (g y - g (y-z))| ≤ L * ‖x-y‖ * ‖z‖) :
    C.residual D ν β x w ≤ L*‖C.B D (w-u)‖^2 := by
  obtain ⟨a,ha,ha',hf⟩ := face_move hu.1 hw hz
  have he := H.normal.equation.le hx hf
  have hu' := (mem_minimizers.mp hu).2
  have hc := bell_combine h hD (zero_le_one : (0:ℝ) ≤ 1) H.normal.lip H.normal.convex
    hx hx ha.le (sub_nonneg.mpr ha'.le) (add_sub_cancel a 1) ν u w
  rw [← add_smul,add_sub_cancel,one_smul,hu'] at hc
  have hq : a • u + (1-a) • w = w - a • (w-u) := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [hq] at hc
  have ht := (abs_le.mp (hl _ (C.drift_mem hD hx w) _ (C.drift_mem hD hx u) _
    ((tangent d).smul_mem a (C.B_mem hD (w-u))))).2
  rw [show C.drift D x w - C.drift D x u = C.B D (w-u) by
    rw [drift,drift,add_sub_add_left_eq_sub,map_sub],norm_smul,Real.norm_eq_abs,abs_of_pos ha] at ht
  simp only [bell,one_mul,drift_sub_action,dot_sub,dot_smul] at he hc hu'
  unfold residual objective
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,hc,ht,hu']

theorem Rank.residual (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic) (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν β, C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β) →
      ∀ x ∈ tangent d, ∀ u ∈ C.minimizers D ν β x, ∀ w ∈ C.actions β x,
      (∀ i, u i = 0 → w i = 0) → C.residual D ν β x w ≤ M*‖w-u‖^2 := by
  obtain ⟨L,hL,hl⟩ := hr.mixed h hD K
  obtain ⟨B,hB,hb⟩ := linear_bound (C.B D)
  refine ⟨L*B^2,by positivity,?_⟩
  intro ν β H x hx u hu w hw hz
  refine (H.face h hD hx hu hw hz (hl _ H.normal.factor H.normal.lip)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2) hL

end Cut
end Whittle
