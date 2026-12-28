/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LPPrices

/-! # Attainment, compactness and finitely many supporting lines for (2.2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {α : ℝ}

theorem compact_feasible (D : Arm d) (α : ℝ) : IsCompact {z | D.feasibleLP α z} := by
  apply (isCompact_Icc (a := (0 : Occupation d)) (b := fun _ _ => 1)).of_isClosed_subset
  · simp only [feasibleLP, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun i => isClosed_iInter fun a =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro z hz
    change D.feasibleLP α z at hz
    exact ⟨hz.1,LP_bounds hz⟩

abbrev PriceLabels (d : ℕ) := Option (Rule d × Rule d)

theorem price_list (hD : D.Stochastic) (hR : D.Recurrent) :
    ∃ v : PriceLabels d → ℝ, ∀ α ∈ Set.Icc (0:ℝ) 1, ∃ k z,
      D.feasibleLP α z ∧ D.payoffLP z = (D.gh (v k)).1 + v k * α := by
  obtain ⟨M,_,_,hM,_⟩ := extremes hD hR
  let v : PriceLabels d → ℝ
    | none => M
    | some (f,g) => D.crossing f g
  refine ⟨v,fun α hα => ?_⟩
  rcases hα.1.eq_or_lt with h|h
  · subst α
    have hf := rule_feasible hD hR (fun _ => false)
    have he := hM.payoff hD hR
    rw [usage_passive] at hf he
    exact ⟨none,_,hf,he⟩
  · obtain ⟨ν,f,g,hf,hg,hl,hu⟩ := bracket hD hR h hα.2
    obtain ⟨z,hz,he⟩ := mixed_optimum hD hR hf hg hl hu
    exact ⟨some (f,g),z,hz,by simp only [v,crossing_eq hD hR hf hg (hl.trans_le hu),he]⟩

theorem lp_attained (hD : D.Stochastic) (hR : D.Recurrent) (h : α ∈ Set.Icc (0:ℝ) 1) :
    ∃ z, D.feasibleLP α z ∧ D.payoffLP z = D.relaxed α := by
  obtain ⟨v,hv⟩ := price_list hD hR
  obtain ⟨k,z,hz,he⟩ := hv _ h
  exact ⟨z,hz,(dual_optimum hD hR hz _ he).1⟩

theorem dual_bound (hD : D.Stochastic) (hR : D.Recurrent) (h : α ∈ Set.Icc (0:ℝ) 1)
    (ν : ℝ) : D.relaxed α ≤ (D.gh ν).1 + ν * α := by
  obtain ⟨z,hz,he⟩ := lp_attained hD hR h
  exact he.symm.trans_le (hz.upper hD hR ν)

theorem finite_lines (hD : D.Stochastic) (hR : D.Recurrent) :
    ∃ n : ℕ, ∃ a b : Fin n → ℝ, ∀ α ∈ Set.Icc (0:ℝ) 1,
      IsLeast (Set.range (fun k => a k * α + b k)) (D.relaxed α) := by
  obtain ⟨v,hv⟩ := price_list hD hR
  let e := Fintype.equivFin (PriceLabels d)
  refine ⟨_,fun i => v (e.symm i),fun i => (D.gh (v (e.symm i))).1,fun α hα => ⟨?_,?_⟩⟩
  · obtain ⟨k,z,hz,he⟩ := hv _ hα
    refine ⟨e k,?_⟩
    simp only [e.symm_apply_apply,add_comm (v k * α),(dual_optimum hD hR hz _ he).2]
  · rintro _ ⟨k,rfl⟩
    exact (dual_bound hD hR hα _).trans_eq (add_comm _ _)

end Arm
end Whittle
