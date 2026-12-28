/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReachableSpace
public import Solutions.Proofs.SlopePositive

/-! # Affine dynamics on the quotient by reachable directions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x y z : V d} {β : ℝ}

def delay (C : Cut d) (D : Arm d) (m : ℕ) :=
  (∀ j < m, ∀ u ∈ C.noiseSpace D, dot C.H ((C.A D ^ j) u) = 0) ∧
    ∃ u ∈ C.noiseSpace D, dot C.H ((C.A D ^ m) u) ≠ 0

theorem Singular.delay (h : C.Singular D) (hS : D.Standard) : ∃ m, C.delay D m := by
  obtain ⟨m,hu,hm⟩ := h.first_observation hS
  exact ⟨m,fun j hj u hs => not_not.mp fun hn => (hm (show j ∈
    {k | ∃ z ∈ C.noiseSpace D, dot C.H ((C.A D ^ k) z) ≠ 0} from ⟨u,hs,hn⟩)).not_gt hj,hu⟩

theorem Singular.kink_mem (h : C.Singular D) (hS : D.Standard) :
    C.change D C.j + C.change D C.ell ∈ C.reachable D := by
  obtain ⟨m,hm,u,hu,hne⟩ := h.delay hS
  have hp (n : ℕ) (hn : n ≤ m) : (C.A D ^ n) u ∈ C.reachable D := by
    induction n with
    | zero => simpa using C.noise_le D hu
    | succ n ih =>
      have hh := C.reachable_branch D true (ih (by omega))
      rw [branch_apply,hm n hn u hu,zero_smul,add_zero] at hh
      rw [pow_succ',mul_apply_eq_comp]
      exact hh
  let v := (C.A D ^ m) u
  have hv : v ∈ C.reachable D := hp m le_rfl
  have he : C.branch D true v - C.branch D false v =
      dot C.H v • (C.change D C.j + C.change D C.ell) := by
    simp only [branch_apply,ite_true,Bool.false_eq_true,ite_false,smul_neg,smul_add]
    abel
  have ht := (C.reachable D).sub_mem (C.reachable_branch D true hv) (C.reachable_branch D false hv)
  rw [he] at ht
  simpa only [inv_smul_smul₀ (show dot C.H v ≠ 0 from hne)] using
    (C.reachable D).smul_mem (dot C.H v)⁻¹ ht

def origin (C : Cut d) (D : Arm d) (β : ℝ) :=
  (-β / slope C D C.j) • resolvent C D (C.change D C.j)

theorem origin_mem (C : Cut d) (hS : D.Standard) (β : ℝ) :
    C.origin D β ∈ tangent d := (tangent d).smul_mem _ (C.resolve hS (C.change_mem hS.1 _)).1

theorem Singular.origin_eq (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) (β : ℝ) :
    C.branch D true (C.origin D β) - β • C.change D C.j = C.origin D β := by
  let v := resolvent C D (C.change D C.j)
  let t := -β / slope C D C.j
  have he : t * dot C.H v - β = t := by
    have ht : t * (1 - dot C.H v) = -β := by
      rw [show 1 - dot C.H v = slope C D C.j by simp [v,slope_eq,s_j,sub_eq_add_neg]]
      exact div_mul_cancel₀ _ (h.positive_side hS hu (.inl rfl)).ne'
    linarith
  change C.branch D true (t • v) - β • C.change D C.j = t • v
  rw [branch_apply,map_smul,dot_smul,ite_eq_left rfl,add_sub_assoc,← sub_smul,he,← smul_add]
  exact congrArg (t • ·) (by rw [← (C.resolve hS (C.change_mem hS.1 C.j)).2]; unfold v; abel)

theorem Singular.mod_branch (h : C.Singular D) (hS : D.Standard) (β : ℝ) (x : V d) :
    C.f D β x - (C.branch D true x - β • C.change D C.j) ∈ C.reachable D := by
  rw [hinge,branch_apply,ite_eq_left rfl,sub_smul,← add_sub_assoc,add_sub_cancel_left]
  exact (C.reachable D).smul_mem _ (h.kink_mem hS)

theorem Singular.mod_sub (h : C.Singular D) (hS : D.Standard) (β : ℝ) (x y : V d) :
    C.f D β x - C.f D β y - C.branch D true (x-y) ∈ C.reachable D := by
  convert (C.reachable D).sub_mem (h.mod_branch hS β x) (h.mod_branch hS β y) using 1
  rw [map_sub]
  abel

theorem Singular.reachable_sub (h : C.Singular D) (hS : D.Standard) (β : ℝ)
    (hx : x-y ∈ C.reachable D) : C.f D β x - C.f D β y ∈ C.reachable D := by
  simpa only [sub_add_cancel] using
    (C.reachable D).add_mem (h.mod_sub hS β x y) (C.reachable_branch D true hx)

theorem Singular.mod_origin (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (β : ℝ) (x : V d) (hz : z ∈ C.noiseSpace D) :
    C.f D β x + z - C.origin D β - C.branch D true (x-C.origin D β) ∈ C.reachable D := by
  convert (C.reachable D).add_mem (h.mod_branch hS β x) (C.noise_le D hz) using 1
  rw [map_sub,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  have ht := h.origin_eq hS hu β
  rw [sub_eq_iff_eq_add.mp ht]
  abel

end Cut
end Whittle
