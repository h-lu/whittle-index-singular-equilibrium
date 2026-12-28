/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LPIdentity
public import Solutions.Proofs.Extreme

/-! # Finite critical prices for arbitrary recurrent arms -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {ν α : ℝ} {f g : Rule d}

def station (D : Arm d) (f : Rule d) : V d :=
  Classical.epsilon fun p => simplex p ∧ linear (D.transition f).transpose p = p

def ruleOcc (D : Arm d) (f : Rule d) : Occupation d := fun i a =>
  if a = f i then D.station f i else 0

def usage (D : Arm d) (f : Rule d) := ∑ i, D.ruleOcc f i true

theorem station_spec (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    simplex (D.station f) ∧ linear (D.transition f).transpose (D.station f) = D.station f :=
  Classical.epsilon_spec (rule_law hD hR f).exists

theorem station_balanced (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    (single hD f).Balanced (D.station f).ofLp :=
  (invariant_iff hD _ _).mp (station_spec hD hR f)

theorem rule_feasible (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    D.feasibleLP (D.usage f) (D.ruleOcc f) := by
  have hp := station_balanced hD hR f
  refine ⟨fun i a => ?_,fun i => ?_,?_,rfl⟩
  · unfold ruleOcc
    split
    · exact hp.1 i
    · exact le_rfl
  · simpa [ruleOcc,ite_mul,single] using (hp.balance i).symm
  · simpa [ruleOcc] using hp.2.1

theorem usage_active (hD : D.Stochastic) (hR : D.Recurrent) :
    D.usage (fun _ => true) = 1 := by
  simpa [usage,ruleOcc] using (station_balanced hD hR (fun _ => true)).2.1

@[simp] theorem usage_passive (D : Arm d) : D.usage (fun _ => false) = 0 := by
  simp [usage,ruleOcc]

theorem optimalRule.payoff (hf : D.optimalRule ν f) (hD : D.Stochastic) (hR : D.Recurrent) :
    D.payoffLP (D.ruleOcc f) = (D.gh ν).1 + ν * D.usage f := by
  apply ((rule_feasible hD hR f).zero_slack hD hR ν).mpr
  intro i a ha
  have he : a = f i := by
    by_contra hn
    simp [ruleOcc,hn] at ha
  exact (slack_iff hD hR ν i a).mpr (he.symm ▸ hf.action i)

theorem closed_rule_set (hD : D.Stochastic) (hR : D.Recurrent) (P : Rule d → Prop) :
    IsClosed {ν | ∃ f, D.optimalRule ν f ∧ P f} := by
  have h : {ν | ∃ f, D.optimalRule ν f ∧ P f} =
      ⋃ f : {f : Rule d // P f}, {ν | D.optimalRule ν f} := by
    ext ν
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    exact ⟨fun ⟨f,hf,hp⟩ => ⟨⟨f,hp⟩,hf⟩,fun ⟨f,hf⟩ => ⟨_,hf,f.property⟩⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun f => (price_interval hD hR f).1

theorem bracket (hD : D.Stochastic) (hR : D.Recurrent) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ (ν : ℝ) (f g : Rule d), D.optimalRule ν f ∧ D.optimalRule ν g ∧
      D.usage f < α ∧ α ≤ D.usage g := by
  let L := {ν | ∃ f, D.optimalRule ν f ∧ D.usage f < α}
  let U := {ν | ∃ g, D.optimalRule ν g ∧ α ≤ D.usage g}
  obtain ⟨M,_,⟨hm,_⟩,⟨hp,_⟩⟩ := extremes hD hR
  have hu : Set.univ ⊆ L ∪ U := by
    intro ν _
    obtain ⟨f,hf⟩ := optimal_exists hD hR ν
    rcases lt_or_ge (D.usage f) α with hl|hg
    · exact Or.inl ⟨f,hf,hl⟩
    · exact Or.inr ⟨f,hf,hg⟩
  obtain ⟨ν,_,⟨f,hf,hl⟩,g,hg,hu⟩ := isPreconnected_closed_iff.mp
    isPreconnected_univ L U (closed_rule_set hD hR _) (closed_rule_set hD hR _) hu
    ⟨M,Set.mem_univ _,_,hp,by rwa [usage_passive]⟩
    ⟨-M,Set.mem_univ _,_,hm,by rwa [usage_active hD hR]⟩
  exact ⟨ν,f,g,hf,hg,hl,hu⟩

def crossing (D : Arm d) (f g : Rule d) :=
  (D.payoffLP (D.ruleOcc g) - D.payoffLP (D.ruleOcc f)) / (D.usage g - D.usage f)

theorem crossing_eq (hD : D.Stochastic) (hR : D.Recurrent) (hf : D.optimalRule ν f)
    (hg : D.optimalRule ν g) (hlt : D.usage f < D.usage g) : D.crossing f g = ν := by
  rw [crossing,div_eq_iff (sub_pos.mpr hlt).ne',hf.payoff hD hR,hg.payoff hD hR]
  ring

theorem mixed_optimum (hD : D.Stochastic) (hR : D.Recurrent) (hf : D.optimalRule ν f)
    (hg : D.optimalRule ν g) (hl : D.usage f < α) (hu : α ≤ D.usage g) :
    ∃ z, D.feasibleLP α z ∧ D.payoffLP z = (D.gh ν).1 + ν * α := by
  have hpos := sub_pos.mpr (hl.trans_le hu)
  let s := (D.usage g - α) / (D.usage g - D.usage f)
  let t := (α - D.usage f) / (D.usage g - D.usage f)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hu) hpos.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl.le) hpos.le
  have hst : s+t = 1 := by unfold s t; field_simp; ring
  have he : s * D.usage f + t * D.usage g = α := by unfold s t; field_simp; ring
  have hc := (rule_feasible hD hR f).combo (rule_feasible hD hR g) hs ht hst
  rw [he] at hc
  refine ⟨_,hc,?_⟩
  rw [payoff_combo,hf.payoff hD hR,hg.payoff hD hR]
  linear_combination (D.gh ν).1 * hst + ν * he

end Arm
end Whittle
