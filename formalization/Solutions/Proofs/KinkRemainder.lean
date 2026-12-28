/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CutKink

/-! # Second differences of the smooth continuation around either side of the cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice.Grid
open scoped ContDiff
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {x v : V d}

namespace Cut

def stepDelta (C : Cut d) (D : Arm d) (β : ℝ) (x v : V d) :=
  C.f D β (x+v)-C.f D β x

theorem step_taylor (C : Cut d) (D : Arm d) {g : V d → ℝ} {L H A : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hs : ContDiff ℝ ∞ g) (hg : ∀ w, ‖iteratedFDeriv ℝ 2 g w‖ ≤ A*(1+‖w‖)^1)
    (hx : ‖C.f D β x‖ ≤ H*(1+‖x‖)) (hv : ‖C.stepDelta D β x v‖ ≤ L*‖v‖) :
    let y := C.f D β x
    |g (C.f D β (x+v)) - (g y + fderiv ℝ g y (C.stepDelta D β x v))| ≤
      A*(1+H)*L^2*(1+L) * (1+‖x‖) * ((1+‖v‖)*‖v‖^2) := by
  have he := taylor_two hs hA hg (C.f D β x) (C.stepDelta D β x v)
  have h₁ : 1+‖C.f D β x‖ ≤ (1+H)*(1+‖x‖) := by linarith [norm_nonneg x]
  have h₂ : 1+‖C.stepDelta D β x v‖ ≤ (1+L)*(1+‖v‖) := by linarith [norm_nonneg v]
  simp only [pow_one,show C.f D β x+C.stepDelta D β x v = C.f D β (x+v)
    from add_sub_cancel _ _] at he
  refine he.trans (le_trans ?_ (le_of_eq (by
    ring : A*((1+H)*(1+‖x‖))*((L*‖v‖)^2*((1+L)*(1+‖v‖))) = _)))
  gcongr

theorem step_remainder (C : Cut d) (D : Arm d) {g : V d → ℝ} {L H A : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hs : ContDiff ℝ ∞ g) (hg : ∀ w, ‖iteratedFDeriv ℝ 2 g w‖ ≤ A*(1+‖w‖)^1)
    (hx : ‖C.f D β x‖ ≤ H*(1+‖x‖)) (hv : ∀ v, ‖C.stepDelta D β x v‖ ≤ L*‖v‖) (v) :
    |midGap (g ∘ C.f D β) v x - midGap (C.kink β) v x *
      fderiv ℝ g (C.f D β x) (C.change D C.j + C.change D C.ell)| ≤
      2*(A*(1+H)*L^2*(1+L)) * (1+‖x‖) * ((1+‖v‖)*‖v‖^2) := by
  have h₁ := C.step_taylor D hA hL hh hs hg hx (hv v)
  have h₂ := C.step_taylor D hA hL hh hs hg hx (hv (-v))
  dsimp only [stepDelta] at h₁ h₂
  rw [norm_neg,← sub_eq_add_neg x v] at h₂
  have he := congrArg (fderiv ℝ g (C.f D β x)) (C.kink_step_gap D β v x)
  rw [map_add,map_smul,smul_eq_mul] at he
  simp only [midGap,Function.comp_apply,abs_le] at h₁ h₂ he ⊢
  constructor <;> linarith only [h₁,h₂,he]

end Cut
end Whittle
