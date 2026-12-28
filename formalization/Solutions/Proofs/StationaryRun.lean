/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryTransfer
public import Solutions.Proofs.PriorityMean

/-! # Tests at multiple times under any invariant WIP law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {b : Budget} {π : CountLaw d}

def nextW (D : Arm d) (b : Budget) (g : Counts d → ℝ) (m : Counts d) :=
  countNext D b g (m,wCounts b m)

theorem run_test (D : Arm d) (g : Counts d → ℝ) (n : ℕ) (h : Past d b) (x : Pop d b) :
    D.run wip (fun _ y => g (counts y)) n h x = (D.nextW b)^[n] g (counts x) := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [run,wip,priority,pmf_pure,Function.iterate_succ_apply',nextW,← wip_counts,
      ← executed,countNext_eq]
    exact sum_congr rfl fun y _ => congrArg (_ * ·) (ih _ y)

namespace StationaryW
variable (H : D.StationaryW b π)
include H

theorem valid : ∀ m ∈ π.support, ValidCounts b m := H.1

theorem onSet : OnSet π (countSet d b) := Invariant.onSet H

theorem iterate (n : ℕ) (g : Counts d → ℝ) :
    ∫ m, (D.nextW b)^[n] g m ∂π.toMeasure = ∫ m, g m ∂π.toMeasure := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    rw [Function.iterate_succ_apply',H.onSet.real,H.onSet.real]
    exact (Invariant.test H _).symm

theorem compare (n : ℕ) {f g : Counts d → ℝ}
    (h : ∀ x : Pop d b, D.run wip (fun _ y => f (counts y)) n [] x ≤ g (counts x)) :
    ∫ m, f m ∂π.toMeasure ≤ ∫ m, g m ∂π.toMeasure := by
  rw [← H.iterate n f]
  refine integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _) ?_
  filter_upwards [H.onSet.ae] with m hm
  obtain ⟨x,rfl⟩ := (mem_countSet.mp hm).lift
  rw [← D.run_test f n [] x]
  exact h x

end StationaryW
end Arm
end Whittle
