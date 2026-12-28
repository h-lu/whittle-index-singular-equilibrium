/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Printed
public import Solutions.Proofs.CalibrationGap

/-! # Supporting proposition • two calibrations and Proposition 6.2 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Printed

/-- Proposition 6.2, pp. 21–22. A fixed 2/5 is regular for the printed data.
The two square-root windows have separate reference fractions. -/
theorem theorem_6_2 :
  (∀ transfer : Bool,
    let D := arm transfer
    let C := cut transfer
    D.Standard ∧ D.PositiveRational ∧ D.index = prices transfer ∧
    C.Singular D ∧ D.Uniform C.q C.p ∧ C.Rank D ∧ C.Strict D (middle transfer) ∧
    C.Improving D (middle transfer) (vec ![-1, 0, 1]) (vec ![0, ratio 1 2, ratio 1 2]) ∧
    OnWindows C.q Budget.t D.lossW ∧ OnWindows C.q Budget.t D.lossOpt ∧
    OnWindows C.q Budget.t D.gain) ∧
  (let D := arm false
   (cut false).q < ratio 2 5 ∧
   (∃ p, D.Fixed (ratio 2 5) p ∧ Regular (ratio 2 5) p ∧ D.Uniform (ratio 2 5) p) ∧
   ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ b : Budget, b.alpha = ratio 2 5 → ∀ ι,
     let err := M * Real.exp (-c * b.N)
     |D.lossW b ι| ≤ err ∧ |D.lossOpt b ι| ≤ err ∧ |D.gain b ι| ≤ err) := by
  constructor
  · intro t D C
    have h := singular t
    have hS := standard t
    have hu := uniform t
    have hs := strict t
    have hi := improvement t
    exact ⟨hS,rational t,indices t,h,hu,rank t,hs,by
      simpa [start,move,ratio,natReal,C,D] using hi,h.w_windows hS hu hs,
      h.opt_windows hS hs,(h.improves hS hu hs (rank t) ⟨_,_,hi⟩).2⟩
  · simpa [ratio,natReal] using
      (And.intro cut_below (And.intro
        (show ∃ p, (arm false).Fixed (2/5) p ∧ Regular (2/5) p ∧ (arm false).Uniform (2/5) p
          from ⟨regularPoint,regular.1,regular.2,attraction _ regular.1⟩)
        exponential))

end Whittle
