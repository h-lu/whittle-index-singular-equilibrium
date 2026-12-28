/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ErrorStep

/-! # Deviation on a fixed horizon and the halving block estimate (2.10) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Concentration
variable {d : ℕ} {D : Arm d} {q : ℝ} {p : V d}

theorem horizon (hD : D.Stochastic) (q : ℝ) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (b : Budget) (x : Pop d b),
      D.run wip (fun _ y => mg c b
        (‖state y - (D.fluid q)^[n] (state x)‖ - C*|b.alpha-q|)) n [] x ≤ C := by
  obtain ⟨L,hL⟩ := D.lip
  induction n with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,fun b x => ?_⟩
    simp [Arm.run, mg]
  | succ n ih =>
    obtain ⟨c,C,hc,hC,h⟩ := ih
    let C' := max (L * (1+C)) (C + bound d)
    have hl : C + bound d ≤ C' := le_max_right _ _
    refine ⟨smaller c L d,C',smaller_pos hc hL.1 hD.1,
      (add_pos hC (bound_pos hD.1)).trans_le hl,fun b x => ?_⟩
    rw [Function.iterate_succ_apply',D.run_add_time wip _ n 1]
    have he := propagate (C := C) hD hL hc (le_max_left _ (C + bound d)) q
      ((D.fluid q)^[n] (state x)) (b := b)
    refine (Arm.run_mono hD wip he n [] x).trans ?_
    rw [D.run_add,Arm.run_const hD]
    exact (add_le_add_left (h b x) _).trans hl

theorem block (hD : D.Stochastic) (hh : D.Halving q p) :
    ∃ (n : ℕ) (c C : ℝ), 0 < n ∧ 0 < c ∧ 0 < C ∧ ∀ (b : Budget) (x : Pop d b),
      D.run wip (fun _ y => mg c b
        (‖state y-p‖ - ‖state x-p‖/2 - C*|b.alpha-q|)) n [] x ≤ C := by
  obtain ⟨n,hn,hh⟩ := hh
  simp only [natReal,Nat.cast_ofNat] at hh
  obtain ⟨c,C,hc,hC,h⟩ := horizon hD q n
  refine ⟨n,c,C,hn,hc,hC,fun b x => ?_⟩
  refine le_trans ?_ (h b x)
  apply Arm.run_mono hD
  intro _ y
  apply mg_mono hc.le
  have h₁ := hh (state x) (counts_valid x).simplex
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (state y) ((D.fluid q)^[n] (state x)) p
  linarith

end Concentration

theorem Proofs.block : BlockGoal := fun _ _ hD _ _ _ hh => Concentration.block hD hh

end Whittle
