/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogSmallPart

/-! # Uniform small-ball probability for a labeled Markov step -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support Support.Logarithmic
namespace LogArm
variable {b : Budget}

theorem noise_small (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N →
      ∀ (x : Pop 4 b) (a : Move b) (z : V 2), ‖z‖ ≤ R →
        c ≤ ∑ y, arm.step x a y * indR (‖noise (rows x a) univ y - z‖ < r) := by
  obtain ⟨c,hc,n₀,H⟩ := sparse r (R+4) hr (by linarith)
  refine ⟨1/2*c,by positivity,n₀,?_⟩
  intro b hn x a z hz
  obtain ⟨s,hs⟩ := H b hn
  let p := rows x a
  have hp : Rows p := rows_ok x a
  change 1/2*c ≤ ∑ y, joint p y * indR (‖noise p univ y - z‖ < r)
  rw [hp.mix_test s (fun y => indR (‖noise p univ y - z‖ < r))]
  refine lower hp.pos hc.le (fun _ => sum_nonneg fun y _ =>
    mul_nonneg (hp.pos y) (indR_nn _)) (noise_typical hp sᶜ) ?_
  intro y hy
  have hz' : ‖z - noise p sᶜ y‖ ≤ R+4 :=
    (norm_sub_le _ _).trans (add_le_add hz hy.le)
  refine (hs p hp (fun i j => row_min _ _ _) _ hz').trans_eq ?_
  apply sum_congr rfl
  intro u _
  rw [noise_mix,show noise p s u - (z - noise p sᶜ y) =
    noise p sᶜ y + noise p s u - z by abel]

end LogArm
end Whittle
