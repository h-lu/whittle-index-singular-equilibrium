/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GlobalResidual
public import Solutions.Proofs.IntegerRounding

/-! # Action comparison on the first minimizing face -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R β : ℝ} {x u v : V d}
variable (H : BranchData C D ν .optimum)
include H

theorem minimum_face (hx : x ∈ tangent d) (hu : u ∈ C.minimizers D ν β x) :
    u ∈ C.face D ν β .optimum (C.proj D x) := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  rw [Cut.face,← (T.optimal H.2.1 H.1 H.2.2.2 β).minima_projection H.2.1 H.1.1 hx]
  exact hu

theorem residual_pos (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) :
    0 ≤ C.residual D ν β x u := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  exact (T.optimal H.2.1 H.1 H.2.2.2 β).residual_nonneg hx hu

theorem gap_nonneg (hx : x ∈ tangent d) (hu : u ∈ C.minimizers D ν β x) :
    0 ≤ secondGap C D ν β .optimum x u := by
  have he := (H.second_least β hx).2 (Set.mem_image_of_mem _ (H.minimum_face hx hu))
  rw [secondGap,sub_sub]
  exact sub_nonneg.mpr he

theorem gap_zero (hx : x ∈ tangent d) {σ : Selector d} (hσ : C.LinearSelects D ν β σ) :
    secondGap C D ν β .optimum x (σ x) = 0 := by
  rw [secondGap,H.second_identity hx (H.minimum_face hx (hσ.1.2 x hx)),
    (H.linearGap_zero _ _ _).mpr (hσ.2 _ hx).2]
  ring

theorem gap_lip (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x ∈ tangent d, ∀ u,
      ∀ v ∈ C.minimizers D ν β x,
        |secondGap C D ν β .optimum x u - secondGap C D ν β .optimum x v| ≤
          A*size x u*‖u-v‖ := by
  obtain ⟨K,hK,hk⟩ := H.2.1.minimum_bound H.1 H.2.2.2 hR
  obtain ⟨A,hA,ha⟩ := (H.objective_jets hR).lip
  refine ⟨A*(2+K),by positivity,?_⟩
  intro β hβ x hx u v hv
  let r := (1+K)*size x u
  have h1 := size_one x u
  have h2 := size_pos x u
  have h3 := le_mul_of_one_le_left h2.le (show 1 ≤ 1+K by linarith)
  have ha' : ‖(x,u)‖ ≤ r := (le_trans (le_add_of_nonneg_left zero_le_one)
    (norm_pair_size x u)).trans h3
  have hb' : ‖(x,v)‖ ≤ r := by
    rw [Prod.norm_def]
    refine max_le (le_trans ?_ h3) ((hk β hβ x hx v hv).trans ?_)
    · unfold size; linarith only [norm_nonneg u]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right (norm_nonneg _)) (by positivity) (by positivity)
  have he := ha _ hβ _ _ _ ha' hb'
  simp only [growth,pow_one,Real.norm_eq_abs,Prod.mk_sub_mk,sub_self,Prod.norm_def,
    norm_zero,max_eq_right (norm_nonneg _)] at he
  rw [secondGap,secondGap,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc A]
  exact mul_le_mul_of_nonneg_left (by unfold r; linarith only [h1]) hA

end Support.BranchData
end Whittle
