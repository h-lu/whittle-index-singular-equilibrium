/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Rounding
public import Solutions.Proofs.ProjectionLaw

/-! # Implementing a count and countdown table by a hard-quota causal policy -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {C : Cut d} {b : Budget} {σ : Selector d} {r : ℝ} {h k : ℕ}
  {T : Table d} {m : Counts d}

theorem Support.ValidTable.feasible (H : ValidTable C b σ r h T) (hk : k < h)
    (hm : ValidCounts b m) : Feasible b m (T k m) := by
  rcases H k hk m hm with ⟨hn,hf⟩
  by_cases he : near C b r k m
  · exact (hn he).1
  · exact (hf he).1

namespace Timed

abbrev State (d : ℕ) (b : Budget) (h : ℕ) := Fin h × Pop d b
abbrev Obs (d : ℕ) := ℕ × Counts d
abbrev Action (d : ℕ) (b : Budget) (h : ℕ) := State d b h → Move b

def carrier (d : ℕ) (b : Budget) (h : ℕ) := range h ×ˢ countSet d b

@[simp] theorem mem_carrier {z : Obs d} :
    z ∈ carrier d b h ↔ z.1 < h ∧ ValidCounts b z.2 := by simp [carrier]

def obs (z : State d b h) : Obs d := (z.1.val,counts z.2)
theorem obs_mem (z : State d b h) : obs z ∈ carrier d b h :=
  mem_carrier.mpr ⟨z.1.isLt,counts_valid _⟩

theorem after_lt (C : Cut d) (b : Budget) (r : ℝ) (hk : k < h) (m : Counts d) :
    after C b r h k m < h := by unfold after; split_ifs <;> omega

theorem timer_lt (C : Cut d) (r : ℝ) (hh : 0 < h) (hist : Past d b) : C.timer r h hist < h := by
  induction hist with
  | nil => exact hh
  | cons z hist ih => exact after_lt C b r ih (counts z.1)

def index (C : Cut d) (r : ℝ) (hh : 0 < h) (hist : Past d b) (x : Pop d b) : State d b h :=
  (⟨C.timer r h hist,timer_lt C r hh hist⟩,x)

def next (C : Cut d) (r : ℝ) (z : State d b h) : Fin h :=
  ⟨after C b r h z.1.val (counts z.2),after_lt C b r z.1.isLt _⟩

theorem index_cons (C : Cut d) (r : ℝ) (hh : 0 < h) (hist : Past d b)
    (x : Pop d b) (a : Move b) (y : Pop d b) :
    index C r hh ((x,a)::hist) y = (next C r (index C r hh hist x),y) := rfl

def policy (C : Cut d) (r : ℝ) (hh : 0 < h) (A : Action d b h) : Policy d b :=
  fun hist x => PMF.pure (A (index C r hh hist x))

def Lifts (T : Table d) (A : Action d b h) :=
  ∀ z, activeCounts z.2 (A z) = T z.1.val (counts z.2)

theorem exists_lift (H : ValidTable C b σ r h T) : ∃ A : Action d b h, Lifts T A := by
  choose A he using fun z : State d b h => (H.feasible z.1.isLt (counts_valid z.2)).lift
  exact ⟨A,he⟩

theorem uses {A : Action d b h} (ha : Lifts T A) (C : Cut d) (r : ℝ) (hh : 0 < h)
    (hist : Past d b) (x : Pop d b) (a : Move b) (he : a ∈ (policy C r hh A hist x).support) :
    activeCounts x a = T (C.timer r h hist) (counts x) := by
  simp only [policy,PMF.support_pure,Set.mem_singleton_iff] at he
  rw [he]
  exact ha _

theorem implements {A : Action d b h} (H : ValidTable C b σ r h T) (ha : Lifts T A)
    (hh : 0 < h) : C.Implements b σ r h (policy C r hh A) := by
  refine ⟨T,?_⟩
  intro hist x a hu m l k
  have he : l = T k m := uses ha C r hh hist x a hu
  have ht := H k (timer_lt _ _ hh hist) m (counts_valid x)
  refine ⟨he,move_feasible x a,?_⟩
  rw [he]
  split
  next hn => exact (ht.1 hn).2
  next hf => exact (ht.2 hf).2

end Timed
end Whittle
