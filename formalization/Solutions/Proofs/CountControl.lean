/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FiniteBias
public import Solutions.Proofs.StationaryTests

/-! # An average-optimal Bellman comparison on the exact finite count control model -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {D : Arm d}

/-- Counts, with the cardinal constraint in the type. -/
abbrev Cell (d : ℕ) (b : Budget) := ↥(countSet d b)

namespace Cell

def ofPop (x : Pop d b) : Cell d b := ⟨counts x, mem_countSet.mpr (counts_valid x)⟩
def rep (m : Cell d b) : Pop d b := Classical.choose (mem_countSet.mp m.2).lift
theorem counts_rep (m : Cell d b) : counts (rep m) = m.val :=
  Classical.choose_spec (mem_countSet.mp m.2).lift

def extend {Y : Type*} [Zero Y] (g : Cell d b → Y) (m : Counts d) : Y :=
  if h : m ∈ countSet d b then g ⟨m,h⟩ else 0

@[simp] theorem extend_apply {Y : Type*} [Zero Y] (g : Cell d b → Y) (m : Cell d b) :
    extend g m.val = g m := by simp [extend, m.2]

@[simp] theorem extend_counts {Y : Type*} [Zero Y] (g : Cell d b → Y) (x : Pop d b) :
    extend g (counts x) = g (ofPop x) := extend_apply g (ofPop x)

theorem feasible (m : Cell d b) (a : Move b) :
    Feasible b m.val (activeCounts (rep m) a) := by
  have h := move_feasible (rep m) a
  rwa [counts_rep] at h

/-- A row is indexed by a quota subset of a canonical labeling.
The image of this action set is the entire feasible set. -/
def control (hD : D.Stochastic) (b : Budget) : FinControl (Cell d b) (Move b) where
  kernel a := {
    P := fun m k => D.countStep m.val (activeCounts (rep m) a) k.val
    nonneg := fun _ _ => Arm.count_nonneg hD _ _ _
    total := fun m => by
      rw [sum_coe_sort (countSet d b) (D.countStep m.val (activeCounts (rep m) a))]
      exact Arm.count_sum hD (feasible m a) }
  reward m a := countReward D b m.val (activeCounts (rep m) a)

theorem step_eq (hD : D.Stochastic) {x : Pop d b} {u a : Move b}
    (ha : activeCounts (rep (ofPop x)) a = activeCounts x u) (g : Cell d b → ℝ) :
    ((control hD b).kernel a).T g (ofPop x) =
      ∑ y, D.step x u y * g (ofPop y) := by
  have he : ((control hD b).kernel a).T g (ofPop x) =
      countNext D b (extend g) (executed x u) := by
    rw [countNext, ← sum_coe_sort]
    refine sum_congr rfl fun k _ => ?_
    change D.countStep (counts x) (activeCounts (rep (ofPop x)) a) k.val * g k = _
    rw [ha, extend_apply]
    rfl
  rw [he, countNext_eq]
  simp only [extend_counts]

theorem reward_eq (hD : D.Stochastic) {x : Pop d b} {u a : Move b}
    (ha : activeCounts (rep (ofPop x)) a = activeCounts x u) :
    (control hD b).reward (ofPop x) a = D.reward x u := by
  rw [Grouped.reward_eq]
  exact congrArg (countReward D b (counts x)) ha

theorem action_equiv (x : Pop d b) (u : Move b) :
    ∃ a : Move b, activeCounts (rep (ofPop x)) a = activeCounts x u := by
  apply Feasible.lift
  rw [counts_rep]
  exact move_feasible x u

end Cell

namespace Arm

def BellmanBounds (D : Arm d) (f : Pop d b → Move b) (g h : Pop d b → ℝ) : Prop :=
  (∀ x, ∑ y, D.step x (f x) y * g y = g x) ∧
  (∀ x, g x + h x = D.reward x (f x) + ∑ y, D.step x (f x) y * h y) ∧
  ∀ x a, (∑ y, D.step x a y * g y) ≤ g x ∧
    D.reward x a + (∑ y, D.step x a y * h y) ≤ g x + h x

theorem count_bounds (hD : D.Stochastic) (b : Budget) :
    ∃ (f : Pop d b → Move b) (u : Counts d → Counts d) (g h : Pop d b → ℝ),
      (∀ x, activeCounts x (f x) = u (counts x)) ∧ D.BellmanBounds f g h := by
  let : Nonempty (Move b) := ⟨topK Fin.val (fun _ => (⟨0,hD.1⟩ : State d))⟩
  obtain ⟨a,g,h,hg,hh,hu⟩ := (Cell.control hD b).adjusted
  let q : Cell d b → Counts d := fun m => activeCounts (Cell.rep m) (a m)
  have hq (x : Pop d b) : Feasible b (counts x) (q (Cell.ofPop x)) :=
    Cell.feasible (Cell.ofPop x) _
  choose f hf using fun x => (hq x).lift
  refine ⟨f, Cell.extend q, g ∘ Cell.ofPop, h ∘ Cell.ofPop, fun x => ?_, ?_, ?_, ?_⟩
  · rw [Cell.extend_counts, hf]
  · intro x
    refine Eq.trans ?_ (congrFun hg (Cell.ofPop x))
    exact (Cell.step_eq hD (a := a (Cell.ofPop x)) (hf x).symm g).symm
  · intro x
    have he : activeCounts (Cell.rep (Cell.ofPop x)) (a (Cell.ofPop x)) =
        activeCounts x (f x) := (hf x).symm
    refine (hh (Cell.ofPop x)).trans (congrArg₂ (· + ·)
      (Cell.reward_eq hD he) (Cell.step_eq hD he h))
  · intro x u
    obtain ⟨a',he⟩ := Cell.action_equiv x u
    have hx := hu (Cell.ofPop x) a'
    rw [Cell.step_eq hD he g, Cell.step_eq hD he h, Cell.reward_eq hD he] at hx
    exact hx

end Arm
end Whittle
