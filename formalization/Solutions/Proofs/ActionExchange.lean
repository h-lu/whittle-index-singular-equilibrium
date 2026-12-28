/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NearMinimum
public import Solutions.Proofs.ChangeMass
public import Solutions.Proofs.MassDiameter

/-! # An exact exchange between two signed action quotas -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {C : Cut d} {x y u w : V d} {β : ℝ}

theorem exchange_up (hu : u ∈ C.actions β x) (hw : w ∈ C.actions β y)
    (hp : 0 ≤ dot C.s (u-w)) :
    ∃ p : V d, u-p ∈ C.actions β y ∧ w+p ∈ C.actions β x ∧
      ‖p‖ ≤ ‖C.H‖ * ‖x-y‖ := by
  let z := vec (fun i => if 0 ≤ C.s i * (u-w) i then (u-w) i else 0)
  have hz : dot C.s (u-w) ≤ dot C.s z := by
    apply sum_le_sum
    intro i _
    rw [show z i = _ from vec_apply _ i]
    split_ifs with h
    · exact le_rfl
    rw [mul_zero]
    exact (not_le.mp h).le
  have he : l1 z = dot C.s z := by
    apply sum_congr rfl
    intro i _
    have ht : 0 ≤ C.s i * z i := by
      unfold z
      rw [vec_apply]
      split_ifs with h
      · exact h
      rw [mul_zero]
    simpa only [abs_mul,C.s_abs,one_mul] using abs_of_nonneg ht
  obtain ⟨a,ha,ha',ht⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a * dot C.s z = dot C.s (u-w) := by
    rcases hp.eq_or_lt with h|h
    · exact ⟨0,le_rfl,zero_le_one,by rw [zero_mul,h]⟩
    have h' := h.trans_le hz
    exact ⟨_,div_nonneg hp h'.le,(div_le_one h').mpr hz,div_mul_cancel₀ _ h'.ne'⟩
  have ht' : dot C.s (a • z) = dot C.s u - dot C.s w := by rw [dot_smul,ht,dot_sub]
  have hn (i) : 0 ≤ (u-a • z) i ∧ 0 ≤ (w+a • z) i := by
    change 0 ≤ u i - a * z i ∧ 0 ≤ w i + a * z i
    unfold z
    rw [vec_apply]
    split_ifs
    · rw [PiLp.sub_apply]
      constructor <;> linarith only [mul_le_of_le_one_left (hu.1 i) ha',
        mul_le_of_le_one_left (hw.1 i) ha',mul_nonneg ha (hu.1 i),mul_nonneg ha (hw.1 i)]
    simpa using And.intro (hu.1 i) (hw.1 i)
  refine ⟨a • z,⟨fun i => (hn i).1,by rw [dot_sub,ht',sub_sub_cancel,hw.2]⟩,
    ⟨fun i => (hn i).2,by rw [dot_add,ht',add_sub_cancel,hu.2]⟩,?_⟩
  refine (norm_le_l1 _).trans ?_
  change l1 (a • z) ≤ _
  rw [l1_smul,abs_of_nonneg ha,he,ht,dot_sub,hu.2,hw.2,
      show β-dot C.H x-(β-dot C.H y) = -dot C.H (x-y) by rw [dot_sub]; ring]
  exact (neg_le_abs _).trans (abs_dot _ _)

theorem exchange (hu : u ∈ C.actions β x) (hw : w ∈ C.actions β y) :
    ∃ p : V d, u-p ∈ C.actions β y ∧ w+p ∈ C.actions β x ∧
      ‖p‖ ≤ ‖C.H‖ * ‖x-y‖ := by
  rcases le_total 0 (dot C.s (u-w)) with h|h
  · exact exchange_up hu hw h
  rw [dot_sub] at h
  obtain ⟨p,hp,hq,hb⟩ := exchange_up hw hu (by rw [dot_sub]; linarith)
  exact ⟨-p,by rwa [sub_neg_eq_add],by rwa [← sub_eq_add_neg],by rwa [norm_neg,norm_sub_rev x]⟩

end Cut
end Whittle
