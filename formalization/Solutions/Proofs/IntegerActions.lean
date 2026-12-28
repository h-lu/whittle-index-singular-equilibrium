/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScaledCounts

/-! # Exact reconstruction of integer allocations from feasible scaled changes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {b : Budget} {m l l' : Counts d}

theorem changes_inv (C : Cut d) (hl : ∀ i, l i ≤ m i) :
    C.changes m (C.changes m l) = l := by
  funext i
  unfold changes
  split
  · exact Nat.sub_sub_self (hl i)
  · rfl

theorem U_inj (C : Cut d) (hl : ∀ i, l i ≤ m i) (hl' : ∀ i, l' i ≤ m i)
    (he : C.U b m l = C.U b m l') : l = l' := by
  have h : C.changes m l = C.changes m l' := by
    funext i
    have hh := C.U_lattice b m l i
    rw [he,C.U_lattice] at hh
    exact_mod_cast hh.symm
  exact (C.changes_inv hl).symm.trans (by rw [h,C.changes_inv hl'])

theorem Singular.realize (h : C.Singular D) (hm : ValidCounts b m)
    {u : V d} (hu : u ∈ C.actions (b.beta C.q) (C.X b m))
    (hc : ∀ i, b.t * u i ≤ proportions b m i ∧ ∃ k : ℕ, u i / b.t = (k : ℝ)) :
    ∃ l, Feasible b m l ∧ u = C.U b m l := by
  choose k hk using fun i => (hc i).2
  have he (i) : u i = b.t * (k i : ℝ) := by
    rw [← hk i,mul_div_cancel₀ _ b.t_pos.ne']
  have hl (i) : k i ≤ m i := by
    have hh := (hc i).1
    rw [he,← mul_assoc,← sq,b.t_sq,← div_eq_inv_mul,proportions,vec_apply,
      div_le_div_iff_of_pos_right b.N_real] at hh
    exact_mod_cast hh
  have hh : u = C.U b m (C.changes m k) := by
    ext i
    rw [he,U,vec_apply,C.changes_inv hl]
  exact ⟨_,(h.U_iff hm (C.changes_le hl)).mp (hh ▸ hu),hh⟩

end Cut

theorem Proofs.integerActions : IntegerActionsGoal := by
  intro d D C _ h b m hm
  refine ⟨h.X_mem hm,fun _ _ hl hl' => C.U_inj hl.2.1 hl'.2.1,fun u => ⟨?_,?_⟩⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨h.U_mem hl,fun i => ⟨C.U_cap b hl.2.1 i,_,C.U_lattice b m l i⟩⟩
  · rintro ⟨hu,hc⟩
    exact h.realize hm hu hc

end Whittle
