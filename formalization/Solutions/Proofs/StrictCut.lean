/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FixedPoint

/-! # The high rule on the closed price interval and uniqueness at a strict price -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {ν : ℝ} {C : Cut d}

theorem Singular.dual (h : C.Singular D) (hν : ν ∈ C.prices D) : dualPrice D C.q C.p ν :=
  Or.inr ⟨C.j,C.ell,h.2.2,h.2.1,hν⟩

theorem Singular.value (h : C.Singular D) (hS : D.Standard) (hν : ν ∈ C.prices D) :
    D.relaxed C.q = (D.gh ν).1 + ν * C.q := (h.1.value hS (h.dual hν)).2

theorem Strict.mem (h : C.Strict D ν) : ν ∈ C.prices D := ⟨h.1.1.le,h.1.2.le⟩

theorem Singular.slack (h : C.Singular D) (hS : D.Standard) (hν : ν ∈ C.prices D)
    (i : State d) : D.slack ν i (C.high i) = 0 :=
  h.1.slack hS (h.dual hν) i _ (by rw [h.occupation,ite_eq_left rfl]; exact h.1.pos hS.1 hS.2.1 _)

theorem Singular.optimal (h : C.Singular D) (hS : D.Standard) (hν : ν ∈ C.prices D) :
    D.optimalRule ν C.high :=
  (Arm.optimalRule_forall hS.1 hS.2.1).mpr fun i =>
    (Arm.slack_iff hS.1 hS.2.1 _ _ _).mp (h.slack hS hν i)

theorem Strict.unique (h : C.Strict D ν) (hS : D.Standard) (f : Rule d)
    (hf : D.optimalRule ν f) : f = C.high := by
  funext i
  have hs := hS.slack (hf.action i)
  by_contra hn
  have he : f i = !(C.high i) := by
    cases h₁ : f i <;> cases h₂ : C.high i <;> simp_all
  rw [he] at hs
  exact (h.2 i).ne' hs

theorem strict_iff (hS : D.Standard) (hν : ν ∈ Set.Ioo (D.index C.ell) (D.index C.j)) :
    C.Strict D ν ↔ ∀ f, D.optimalRule ν f → f = C.high := by
  refine ⟨fun h => h.unique hS,fun hu => ⟨hν,fun i => ?_⟩⟩
  apply (Arm.slack_nonneg hS.1 hS.2.1 ν i (!C.high i)).lt_of_ne
  intro he
  have ha := (Arm.slack_iff hS.1 hS.2.1 _ _ _).mp he.symm
  obtain ⟨f,hf,hfi⟩ := (Arm.optimal_action_rule _ _).mp ha
  rw [hu f hf] at hfi
  cases h : C.high i <;> simp [h] at hfi

theorem Strict.unique_occupation (hs : C.Strict D ν) (h : C.Singular D) (hS : D.Standard)
    {z : Occupation d} (hz : D.feasibleLP C.q z) (he : D.payoffLP z = D.relaxed C.q) :
    z = priorityMass C.q C.p := by
  have ht := (hz.zero_slack hS.1 hS.2.1 ν).mp (he.trans (h.value hS hs.mem))
  have h0 (i) : z i (!C.high i) = 0 := by
    exact (hz.1 _ _).eq_of_not_lt (fun hp => (hs.2 i).ne' (ht i _ hp)) |>.symm
  let u := fun i => ∑ a, z i a
  have hz' (i a) : z i a = if a = C.high i then u i else 0 := by
    have hi := h0 i
    cases ha : C.high i <;> cases a <;> simp [u,ha] at hi ⊢ <;> simp [hi]
  have hb : (Arm.single hS.1 C.high).Balanced u := by
    rw [FinChain.balanced_iff]
    refine ⟨fun _ => sum_nonneg fun _ _ => hz.1 _ _,hz.2.2.1,fun k => ?_⟩
    refine Eq.trans ?_ (hz.2.1 k).symm
    exact sum_congr rfl fun i _ => by simp [hz',ite_mul,Arm.single]
  have hu := hb.unique (hS.2.1.positive hS.1 C.high) (h.balanced hS.1)
  exact funext fun i => funext fun a => by rw [hz',hu,h.occupation]

end Cut

theorem Proofs.strictCut : StrictCutGoal := by
  intro d D C hS h
  exact ⟨fun _ hv => ⟨h.optimal hS hv,h.slack hS hv⟩,fun ν hv =>
    ⟨Cut.strict_iff hS hv,fun hs _ hz he => hs.unique_occupation h hS hz he⟩⟩

end Whittle
