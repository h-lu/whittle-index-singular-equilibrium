/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogClock

/-! # Return geometry before the deterministic entrance time -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {v : V 2} {x : Pop 4 b} {m : ℕ}

def cone (v : V 2) := v 1 ≤ 0 ∨ v 0 ≤ -(v 1)/4

theorem cone_step (h : cone v ∨ v 0 < 0) : cone (passiveMap v) := by
  rw [cone,passive_map_zero,passive_map_one]
  by_cases hv : v 1 ≤ 0
  · left; linarith
  right
  rcases h with h|h
  · linarith [h.resolve_left hv]
  linarith

theorem crossing_separated (hv : cone v) {u : V 2} (hu : 0 ≤ u 0) (hw : jordan u < 0) :
    infinityNorm v ≤ 4 * infinityNorm (u-v) := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp (inf_bounds (u-v)).1
  obtain ⟨h₂,h₃⟩ := abs_le.mp (inf_bounds (u-v)).2
  simp only [PiLp.sub_apply] at h₀ h₁ h₂ h₃
  rw [jordan] at hw
  refine max_le (abs_le.mpr ?_) (abs_le.mpr ?_) <;>
    rcases hv with hv|hv <;> constructor <;> linarith

def firstInside (v : V 2) (m : ℕ) :=
  IsLeast {j | infinityNorm (passiveMap^[j] v) ≤ threshold} m

theorem first_exists (x : Pop 4 b) : ∃ m, firstInside (scaled x) m ∧ m ≤ horizon b := by
  classical
  have h : ∃ m, infinityNorm (passiveMap^[m] (scaled x)) ≤ threshold :=
    ⟨horizon b,horizon_passive x⟩
  refine ⟨Nat.find h,⟨Nat.find_spec h,fun _ hj => Nat.find_min' h hj⟩,
    Nat.find_min' h (horizon_passive x)⟩

theorem first_next (h : firstInside v (m+1)) : firstInside (passiveMap v) m := by
  constructor
  · exact h.1
  · intro j hj
    have h' : m+1 ≤ j+1 := h.2 hj
    omega

theorem first_far (h : firstInside v (m+1)) :
    threshold < (15/16)^m * infinityNorm v := by
  apply lt_of_lt_of_le _ (passive_iter _ _)
  by_contra! he
  have : m+1 ≤ m := h.2 he
  omega

theorem passive_noise (hx : scaled x 0 < 0) (y : Pop 4 b) :
    scaled y = passiveMap (scaled x) + error x y := by
  have hz : shortage (comp x) < 0 := lt_of_not_ge (fun h => hx.not_ge (scaled_nonneg.mpr h))
  have hm : middle (comp x) = 0 := by
    rw [middle,max_eq_right hz.le,min_eq_left (show 0 ≤ comp x 1 from (counts_valid x).simplex.1 1)]
  ext k
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,PiLp.add_apply,passive_map_zero,
    passive_map_one,scaled,error,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,
    predictor_zero,predictor_one,hm] <;> ring

theorem passive_error (hx : scaled x 0 < 0) (v : V 2) (y : Pop 4 b) :
    infinityNorm (scaled y - passiveMap v) ≤
      15/16 * infinityNorm (scaled x - v) + ‖error x y‖ := by
  have h : passiveMap (scaled x) - passiveMap v = passiveMap (scaled x - v) := by
    ext k
    fin_cases k <;> simp <;> ring
  rw [passive_noise hx,add_sub_right_comm,h]
  exact (inf_add _ _).trans (add_le_add (passive_contract _) (inf_norm _))

end LogArm
end Whittle
