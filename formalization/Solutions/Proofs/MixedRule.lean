/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Causal
public import Solutions.Proofs.OnePath

/-! # Randomized single-arm rules and the stationary occupation equations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {α : ℝ} {z : Occupation d}

def mixed (hD : D.Stochastic) (σ : OneRule d) : FinChain (State d) where
  P i j := ∑ a, (σ i a).toReal * D.P a i j
  nonneg i j := sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hD.nonneg ..)
  total i := by rw [sum_comm]; simp only [← mul_sum,hD.total,mul_one,pmf_total]

theorem mixed_test (hD : D.Stochastic) (σ : OneRule d) (v : State d → ℝ) (i : State d) :
    (mixed hD σ).T v i = ∑ a, (σ i a).toReal * ∑ j, D.P a i j * v j := by
  simp only [FinChain.apply,mixed,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem mixed_positive (hD : D.Stochastic) (hR : D.Recurrent) (σ : OneRule d) :
    (mixed hD σ).Positive := by
  have h (i) : ∃ a, 0 < (σ i a).toReal := by
    obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (s := univ)
      (f := fun a => (σ i a).toReal) (fun _ _ => ENNReal.toReal_nonneg)).mp
      (by rw [pmf_total]; exact one_pos)
    exact ⟨a,ha⟩
  choose f hf using h
  exact (hR.positive hD f).mono fun i j hp =>
    sum_pos' (f := fun a => (σ i a).toReal * D.P a i j)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hD.nonneg ..))
      ⟨f i,mem_univ _,mul_pos (hf i) hp⟩

theorem mixed_balanced (hD : D.Stochastic) (hz : D.feasibleLP α z) {σ : OneRule d}
    (hσ : Implements z σ) : (mixed hD σ).Balanced (fun i => ∑ a, z i a) := by
  rw [FinChain.balanced_iff]
  refine ⟨fun _ => sum_nonneg fun _ _ => hz.1 _ _,hz.2.2.1,fun j => ?_⟩
  refine Eq.trans ?_ (hz.2.1 j).symm
  exact sum_congr rfl fun i _ => by
    simp only [mixed,mul_sum, ← mul_assoc, ← hσ _ _]

theorem feasible_implements (hz : D.feasibleLP α z) : ∃ σ, Implements z σ := by
  have h (i) := normalize false (z i) (hz.1 i) _ rfl
  exact Classical.axiomOfChoice h

theorem feasible_pos (hD : D.Stochastic) (hR : D.Recurrent) (hz : D.feasibleLP α z)
    (i : State d) : 0 < ∑ a, z i a := by
  obtain ⟨σ,hσ⟩ := feasible_implements hz
  exact (mixed_positive hD hR σ).pos (mixed_balanced hD hz hσ) i

theorem mixed_poisson (hD : D.Stochastic) (hR : D.Recurrent)
    (hz : D.feasibleLP α z) {σ : OneRule d} (hσ : Implements z σ)
    (r : State d → Bool → ℝ) :
    ∃ h : State d → ℝ, ∀ i, (∑ j, ∑ a, z j a * r j a) + h i =
      (∑ a, (σ i a).toReal * r i a) + (mixed hD σ).T h i := by
  obtain ⟨g,h,_,he⟩ := (mixed_positive hD hR σ).poisson (fun i =>
    ∑ a, (σ i a).toReal * r i a) ⟨0,hD.1⟩
  have hg := (mixed_balanced hD hz hσ).gain he
  simp only [mul_sum,← mul_assoc, ← hσ _ _] at hg
  exact ⟨h,by rwa [hg]⟩

end Arm
end Whittle
