/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AveragedRows

/-! # Continuity and branch-specific growth of the cross-innovation term -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch} {y : V d}
    {f g : ℝ → V d → ℝ}

namespace Cut

theorem Profile.sub (F : C.Profile D k f) (G : C.Profile D k g) :
    C.Profile D k (fun β y => f β y - g β y) := by
  refine ⟨F.cont.sub G.cont,?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := F.growth R hR
  obtain ⟨B,hB,hb⟩ := G.growth R hR
  refine ⟨A+B,by positivity,fun β hβ y hy => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (ha _ hβ _ hy) (hb _ hβ _ hy))

theorem Profile.raise (F : C.Profile D k f) :
    C.Profile D (k+1) f := by
  refine ⟨F.cont,?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := F.growth R hR
  refine ⟨A,hA,fun β hβ y hy => (ha β hβ y hy).trans ?_⟩
  rw [pow_succ,← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

theorem Rows.on_mean {b : ℝ → V d → V d → ℝ} (F : C.Rows D k b)
    (H : BranchData C D ν i) (L : V d →L[ℝ] V d) :
    C.Profile D (k+1) (fun β y => b β y (L (C.projectedMean D ν β i y))) := by
  refine ⟨F.joint.comp (continuous_fst.prodMk (continuous_snd.prodMk
    (L.continuous.comp H.mean_cont))),?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := F.growth hR
  obtain ⟨B,hB,hb⟩ := H.mean_bound hR
  refine ⟨A*(‖L‖*B),by positivity,fun β hβ y hy => (ha β hβ y hy _).trans ?_⟩
  have ht := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans (hb β hβ y hy)) (norm_nonneg L))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem cross_int (β : ℝ) (y : V d) :
    Integrable (C.cross D ν β i y) (C.noise D) := by
  have hi := H.B0_rows.integral β (C.projectedMean D ν β i y) 0 1
  simp only [one_apply_eq_self,zero_add] at hi
  unfold Cut.cross
  simp only [C.nextY_proj]
  exact hi

theorem cross_eq {L : V d →L[ℝ] V d} (hL : C.Lifts D L) (β : ℝ) (y : V d) :
    (∫ z, C.cross D ν β i y z ∂C.noise D) =
      C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.regress D L z)) y -
      C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.regress D L (C.projectedMean D ν β i y))) y := by
  simp only [Cut.cross,C.nextY_proj,C.Ykernel_smooth]
  rw [H.B0_rows.cross_integral hL,Cut.proj_self (C.mean_mem D ν β i y)]
  rfl

theorem cross_profile :
    C.Profile D (rowDegree i+1) (fun β y => ∫ z, C.cross D ν β i y z ∂C.noise D) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  simp_rw [H.cross_eq hL]
  exact ((H.B0_rows.evaluate (C.regress D L)).kernel H).sub
    ((H.B0_rows.kernel H).on_mean H (C.regress D L))

end Support.BranchData
end Whittle
