/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Extreme

/-! # Least passive price and the stronger nested-rule convention -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Arm
variable {d : ℕ} {D : Arm d} {ν μ : ℝ}

theorem passive_least (hD : D.Stochastic) (hR : D.Recurrent) (i : State d) :
    IsLeast {ν | D.optimalAction ν i false} (D.index i) := by
  obtain ⟨A,_,hA⟩ := constant_rule hD hR true
  obtain ⟨B,_,hB⟩ := constant_rule hD hR false
  have ne : {ν | D.optimalAction ν i false}.Nonempty :=
    ⟨B,(hB B le_rfl).1.action i⟩
  have hb : BddBelow {ν | D.optimalAction ν i false} := by
    refine ⟨-A,fun ν hν => ?_⟩
    by_contra! h
    exact (hA ν (by simp; linarith)).2 i hν
  exact ⟨(optimal_closed hD hR i false).csInf_mem ne hb,fun _ h => csInf_le hb h⟩

theorem passive_iff (hD : D.Stochastic) (hR : D.Recurrent) (hI : D.Indexable)
    (i : State d) (ν : ℝ) : D.optimalAction ν i false ↔ D.index i ≤ ν := by
  have h := passive_least hD hR i
  refine ⟨fun hf => h.2 hf,fun hv => ?_⟩
  rcases hv.eq_or_lt with he|hl
  · rw [← he]; exact h.1
  · exact hI _ _ hl _ h.1

theorem active_below (hD : D.Stochastic) (hR : D.Recurrent)
    (i : State d) (ν : ℝ) (hle : ν ≤ D.index i) : D.optimalAction ν i true := by
  have hh : Set.Iio (D.index i) ⊆ {μ | D.optimalAction μ i true} :=
    fun _ hμ => action_of_not (a := false) hD hR fun h =>
      (not_le.mpr hμ) ((passive_least hD hR i).2 h)
  have hc := closure_minimal hh (optimal_closed hD hR i true)
  rw [closure_Iio] at hc
  exact hc hle

theorem Nested.incompatible (h : D.Nested) (hlt : ν < μ) (i : State d)
    (hf : D.optimalAction ν i false) : ¬ D.optimalAction μ i true := by
  intro ha
  obtain ⟨f,hf,hi⟩ := (optimal_action_rule i false).mp hf
  obtain ⟨g,hg,hg'⟩ := (optimal_action_rule i true).mp ha
  exact Bool.false_ne_true (hi.symm.trans (h ν μ hlt f g hf hg i hg'))

theorem Nested.indexable (h : D.Nested) (hD : D.Stochastic) (hR : D.Recurrent) :
    D.Indexable := fun _ _ hlt i hf => action_of_not (a := true) hD hR (h.incompatible hlt i hf)

theorem nested_iff (hD : D.Stochastic) (hR : D.Recurrent) :
    D.Nested ↔ ∀ i ν, D.index i < ν → ¬ D.optimalAction ν i true := by
  refine ⟨fun h i _ hlt => h.incompatible hlt i (passive_least hD hR i).1,?_⟩
  intro h ν μ hlt f g hf hg i ha
  have ht := hg.action i
  rw [ha] at ht
  have hn : ¬D.index i ≤ ν := fun hl => h i μ (hl.trans_lt hlt) ht
  have he := hf.action i
  cases hi : f i with
  | false =>
    rw [hi] at he
    exact (hn ((passive_least hD hR i).2 he)).elim
  | true => rfl

theorem Standard.passive (h : D.Standard) (i : State d) (ν : ℝ) :
    D.optimalAction ν i false ↔ D.index i ≤ ν := passive_iff h.1 h.2.1 h.2.2.1 _ _

theorem Standard.active (h : D.Standard) (i : State d) (ν : ℝ) (hν : ν ≤ D.index i) :
    D.optimalAction ν i true := active_below h.1 h.2.1 _ _ hν

theorem Standard.slack (h : D.Standard) {i : State d} {a : Bool}
    (ha : D.optimalAction ν i a) : D.slack ν i a = 0 :=
  (slack_iff h.1 h.2.1 _ _ _).mpr ha

end Arm

theorem Proofs.index : IndexGoal := by
  intro d D hD hR
  exact ⟨fun h => h.indexable hD hR, fun hI => ⟨fun i => ⟨Arm.passive_least hD hR i,
    Arm.passive_iff hD hR hI i,Arm.active_below hD hR i⟩,Arm.nested_iff hD hR⟩⟩

end Whittle
