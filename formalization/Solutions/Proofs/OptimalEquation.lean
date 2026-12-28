/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScalarLimit

/-! # The selected bias, every optimal feedback and a uniform drift on quota windows -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K R : ℝ} {x u : V d} {σ : Selector d}

theorem bell_one (C : Cut d) (D : Arm d) (ν β : ℝ) (x : V d) :
    C.bell D ν 1 (C.v D ν β) x = C.objective D ν β x := by
  funext u
  rw [bell,one_mul,objective]

theorem mem_minimizers :
    u ∈ C.minimizers D ν β x ↔ u ∈ C.actions β x ∧
      C.bell D ν 1 (C.v D ν β) x u = C.JOpt D ν β + C.v D ν β x := by
  rw [bell_one]
  simp only [minimizers,Set.mem_ofPred,residual,sub_eq_zero]

theorem Selects.feasible (H : C.Selects D ν β σ) (hx : x ∈ tangent d) :
    σ x ∈ C.actions β x := (H.2 _ hx).1

theorem Selects.zero (H : C.Selects D ν β σ) (hx : x ∈ tangent d) :
    C.residual D ν β x (σ x) = 0 := (H.2 _ hx).2

namespace Candidate
variable (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
include H

theorem acoe : C.ACOE D ν β := by
  intro x hx
  rw [← bell_one]
  exact H.normal.equation _ hx

theorem residual_nonneg (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) :
    0 ≤ C.residual D ν β x u :=
  sub_nonneg.mpr ((H.acoe _ hx).2 (Set.mem_image_of_mem _ hu))

theorem select (h : C.Singular D) (hD : D.Stochastic) :
    ∃ σ, C.Selects D ν β σ := by
  obtain ⟨σ,hσ,he⟩ := H.normal.equation.selector h hD one_pos.le H.normal.lip
    H.normal.convex ⟨H.normal.lip.pos,fun x y => by
      simp only [add_sub_add_left_eq_sub]
      exact H.normal.lip.bound _ _⟩
  exact ⟨σ,hσ,fun x hx => mem_minimizers.mpr (he x hx)⟩

theorem verify (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hσ : C.Selects D ν β σ) : C.OptimalSelector D ν β σ := by
  intro x hx
  refine ⟨(Decision.selector_law h hS.1 hx hσ.1 (fun _ hy => hσ.feasible hy)).exists,?_⟩
  intro ρ ha hf
  refine (H.average hS hs ha ?_).2
  intro n
  filter_upwards [(ha.2.2 n).1,hf n] with ω hw he
  rw [he]
  exact (mem_minimizers.mp (hσ.2 _ hw.1)).2

end Candidate

theorem TrackingData.drift (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hR : 0 < R) :
    ∃ a v M r : ℝ, 0 < a ∧ 0 < M ∧ 0 < r ∧ r < 1 ∧
      ∀ β : ℝ, |β| ≤ R → C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β)
        (lyapunov C D ν β a v) M r := by
  obtain ⟨a,b,B,P,_⟩ := hs.penalty hS one_pos
  obtain ⟨U,hU,hl⟩ := T.inherited h hS hs (half_pos P.pos) hR
  obtain ⟨M,r,hM,hr,hr',he⟩ := P.drift hS T.k_nonneg (T.topCost_pos hR.le).le hU
  exact ⟨a,U+1,M,r,P.pos,hM,hr,hr',fun β hb =>
    he _ _ _ (T.optimal h hS hs β).normal (T.opt_bound h hS hs hb).2
      (hl _ hb _ (T.v_limit h hS hs β))⟩

end Cut

theorem Proofs.drift : DriftGoal := by
  intro d D C ν hS h hs R hR
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨a,v,M,r,ha,hM,hr,hr',he⟩ := T.drift h hS hs hR
  refine ⟨a,v,M,r,ha,hM,hr,hr',?_⟩
  intro β hb
  have H := he β hb
  intro L x hx
  refine ⟨C.norm_series hS hx,H.lower x hx,H.upper x hx,H.lip x hx,?_⟩
  intro u hu
  have hp := (T.optimal h hS hs β).residual_nonneg hx hu
  exact ⟨hp,H.step x hx u hu _ hp (by rw [Cut.bell_one,Cut.residual,add_sub_cancel])⟩

end Whittle
