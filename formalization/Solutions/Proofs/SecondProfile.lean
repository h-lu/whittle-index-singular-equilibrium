/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LinearMinimum

/-! # Joint continuity and growth of the minimized second-stage cost -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Metric Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β γ R : ℝ} {i : Branch} {x y : V d}
    (H : BranchData C D ν i)
include H

theorem min_abs (hx : x ∈ C.visible D) (hy : y ∈ C.visible D)
    (hr : ∀ u ∈ C.face D ν β i x, ‖u‖ ≤ R) (hr' : ∀ u ∈ C.face D ν γ i y, ‖u‖ ≤ R) :
    |C.minRow D ν β i x - C.minRow D ν γ i y| ≤
      (‖C.rowVector D ν β i x‖ + ‖C.rowVector D ν γ i y‖) *
        hausdorffDist (C.face D ν β i x) (C.face D ν γ i y) +
      R * ‖C.rowVector D ν β i x - C.rowVector D ν γ i y‖ := by
  have ht := H.min_diff hy hx hr' β
  rw [add_comm ‖C.rowVector D ν γ i y‖,hausdorffDist_comm,norm_sub_rev] at ht
  exact abs_le.mpr ⟨by linarith only [H.min_diff hx hy hr γ],ht⟩

theorem faces_limit {p : ℕ → ℝ × V d} {q : ℝ × V d} (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => hausdorffDist (C.face D ν (p n).1 i (C.proj D (p n).2))
      (C.face D ν q.1 i (C.proj D q.2))) atTop (𝓝 0) := by
  have ht := ((C.proj D).continuous.tendsto _).comp hp.snd_nhds
  cases i with
  | priority =>
    simp only [Cut.face,hausdorffDist_singleton]
    have hw := (C.w_cont.tendsto _).comp (hp.fst_nhds.prodMk_nhds ht)
    simp only [Function.comp_def] at hw
    exact tendsto_iff_dist_tendsto_zero.mp hw
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    exact T.face_limit H.2.1 H.1 H.2.2.2 H.2.2.1 (C.proj_mem D q.2) hp.fst_nhds
      (fun _ => C.proj_mem D _) ht

set_option maxHeartbeats 450000 in
theorem min_cont :
    Continuous (fun p : ℝ × V d => C.minRow D ν p.1 i (C.proj D p.2)) := by
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  obtain ⟨R,hR,hq,hp'⟩ := bound_sequence hp.fst_nhds
  obtain ⟨M,_,hq',hp''⟩ := bound_sequence hp.snd_nhds.norm
  obtain ⟨A,hA,ha⟩ := H.face_bound hR
  have hB (β : ℝ) (hβ : |β| ≤ R) (y : V d) (hy : |‖y‖| ≤ M) (u)
      (hu : u ∈ C.face D ν β i (C.proj D y)) : ‖u‖ ≤ A*(1+M) :=
    (ha β hβ _ (C.proj_mem D _) u hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((C.norm_proj D y).trans ((le_abs_self _).trans hy))) hA.le)
  let v := fun z : ℝ × V d => C.rowVector D ν z.1 i (C.proj D z.2)
  have hv : Continuous v := H.d0_rows.coeff_cont
  have ht := (hv.tendsto q).comp hp
  have hh := ((ht.norm.add_const ‖v q‖).mul (H.faces_limit hp)).add
    ((ht.sub_const (v q)).norm.const_mul (A*(1+M)))
  rw [mul_zero,sub_self,norm_zero,mul_zero,add_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hh
  intro n
  rw [Real.norm_eq_abs]
  exact H.min_abs (C.proj_mem D _) (C.proj_mem D _) (hB _ (hp' n) _ (hp'' n)) (hB _ hq _ hq')

theorem min_profile : C.Profile D (rowDegree i+1) (fun β => C.minRow D ν β i) := by
  refine ⟨H.min_cont,?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := H.face_bound hR
  obtain ⟨B,hB,hb⟩ := H.d0_rows.growth hR
  refine ⟨B*A,by positivity,?_⟩
  intro β hβ y hy
  obtain ⟨w,hw,he⟩ := (H.least β hy).1
  rw [← he]
  refine (hb β hβ y hy w).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ha β hβ y hy w hw) hB) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem second_profile : C.Profile D (growth i) (fun β => C.secondCost D ν β i) := by
  rw [growth_eq]
  exact (H.skew_profile.raise.add H.cross_profile).add H.min_profile

end Support.BranchData
end Whittle
