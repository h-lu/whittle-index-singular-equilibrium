/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogRadius

/-! # Pointwise power saving with a separate linear remainder -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
namespace Transfer
variable {A B a c : ℝ}

/-- The second summand needs only a first moment. Setting it to zero gives the
estimate on ordinary rounded steps. -/
theorem splitting (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (ha : 0 < a) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
    ∀ t, 0 < t → t ≤ 1 → ∀ s y z v : ℝ, 0 ≤ z → s ≤ y+z →
      v ≤ B*t*s → (∀ r, s ≤ r → v ≤ radiusError A c t r) →
        v ≤ K*rate δ t*exp (a*y^2) + 2*B*t*z := by
  obtain ⟨δ,hd,hd',he⟩ := radius hA hc ha
  let J := 2*(1+1/(a/2))
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨δ,2*A+B*J,hd,hd',by positivity,?_⟩
  intro t ht hu s y z v hz hs hv hl
  obtain ⟨r,hr,hg,hq⟩ := he t ht hu
  have hp := rate_pos δ ht
  rcases le_total s r with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine ((hl _ h).trans hg).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_pos hB hJ).le)
      hp.le) ?_
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  rcases le_total s (2*y) with hy|hy
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have he' : s ≤ J*t^δ*exp (a*y^2) := (cut_tail ha hr h hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hJ.le) (exp_pos _).le)
    refine (hv.trans (mul_le_mul_of_nonneg_left he' (mul_pos hB ht).le)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (show 0 ≤ 2*A by positivity)) hp.le)
      (exp_pos _).le)
    unfold rate
    ring
  apply le_add_of_nonneg_of_le (by positivity)
  exact (hv.trans (mul_le_mul_of_nonneg_left (show s ≤ 2*z by linarith only [hy,hs])
    (mul_pos hB ht).le)).trans_eq (by ring)

end Transfer
end Whittle
