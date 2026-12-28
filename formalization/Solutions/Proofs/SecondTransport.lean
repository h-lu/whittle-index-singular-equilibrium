/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondJets
public import Solutions.Proofs.FaceGrowth

/-! # Passing objective estimates to the value over a moving face -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}

def Cut.FaceMove (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (r M : ℝ) : Prop :=
  ∀ x y : V d, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ u ∈ C.face D ν β i (C.proj D x),
    ∃ v ∈ C.face D ν β i (C.proj D y), ‖u-v‖ ≤ M * ‖x-y‖

theorem Cut.w_move (C : Cut d) (D : Arm d) (ν β r : ℝ) :
    C.FaceMove D ν β .priority r (2*‖C.H‖) := by
  intro x y _ _ u hu
  change u = C.w β (C.proj D x) at hu
  refine ⟨C.w β (C.proj D y),rfl,?_⟩
  rw [hu]
  refine (C.w_bound _ _ _ _).trans ?_
  rw [sub_self,abs_zero,add_zero,mul_assoc,← map_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (C.norm_proj D _) (norm_nonneg _))
    (by norm_num)

theorem Cut.TransportBound.move {β M r : ℝ} (H : C.TransportBound D ν β M) (hM : 0 < M)
    (hr : 1 ≤ r) : C.FaceMove D ν β .optimum r (expQuad M r) := by
  intro x y hx hy u hu
  obtain ⟨v,hv,he⟩ := H r hr _ (C.proj_tangent D x) _ (C.proj_tangent D y)
    ((C.norm_proj D _).trans hx) ((C.norm_proj D _).trans hy) u hu
  refine ⟨v,hv,he.trans ?_⟩
  rw [← map_sub]
  exact mul_le_mul_of_nonneg_left (C.norm_proj D _) (expQuad_pos hM _).le

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem second_move (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ r, 1 ≤ r → ∀ M, 0 ≤ M →
      C.FaceMove D ν β i r M → ∀ x ∈ tangent d, ∀ y ∈ tangent d, ‖x‖ ≤ r → ‖y‖ ≤ r →
        |secondBias C D ν β i x - secondBias C D ν β i y| ≤
          A*(1+r)^2*(1+M)*‖x-y‖ := by
  obtain ⟨A,hA,ha⟩ := ((H.objective_jets hR).raise
    (show growth i ≤ 2 by cases i <;> decide)).lip
  obtain ⟨B,hB,hb⟩ := H.face_bound hR
  refine ⟨A*(1+B)^2,by positivity,?_⟩
  intro β hβ r hr M hM ht
  let P := r+B*(1+r)
  have hw (x : V d) (hx : ‖x‖ ≤ r) (u) (hu : u ∈ C.face D ν β i (C.proj D x)) :
      ‖(x,u)‖ ≤ P := by
    have hm := hb β hβ _ (C.proj_mem D x) _ hu
    have hp := (C.norm_proj D x).trans hx
    rw [Prod.norm_def]
    unfold P
    exact max_le (by nlinarith) (by nlinarith)
  have step (x y : V d) (hx : x ∈ tangent d) (hy : y ∈ tangent d) (hx' : ‖x‖ ≤ r)
      (hy' : ‖y‖ ≤ r) : secondBias C D ν β i x - secondBias C D ν β i y ≤
      A*(1+B)^2*(1+r)^2*(1+M)*‖x-y‖ := by
    obtain ⟨u,hu,he⟩ := (H.second_least β hy).1
    obtain ⟨v,hv,hv'⟩ := ht y x hy' hx' u hu
    have hl := (H.second_least β hx).2 (Set.mem_image_of_mem _ hv)
    have hq := ha β hβ P (x,v) (y,u) (hw x hx' v hv) (hw y hy' u hu)
    have hn : ‖(x,v)-(y,u)‖ ≤ (1+M)*‖x-y‖ := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,norm_sub_rev v]
      rw [norm_sub_rev y] at hv'
      rw [add_mul,one_mul]
      exact max_le (le_add_of_nonneg_right (by positivity))
        (hv'.trans (le_add_of_nonneg_left (norm_nonneg _)))
    rw [Real.norm_eq_abs] at hq
    refine le_trans ?_ ((le_abs_self _).trans (hq.trans
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)))
    · dsimp only
      linarith only [hl,he]
    unfold P
    ring
  intro x hx y hy hx' hy'
  rw [abs_sub_le_iff]
  exact ⟨step x y hx hy hx' hy',by rw [norm_sub_rev x]; exact step y x hy hx hy' hx'⟩

end Support.BranchData
end Whittle
