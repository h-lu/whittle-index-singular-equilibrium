/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleOscillation

/-! # Uniform geometric summability of the centered second-order cost -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos)
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch}
    (H : BranchData C D ν i)
include H

theorem S_bound (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ β, |β| ≤ R → |S C D ν β i| ≤ L := by
  have hs : (Set.Icc (-R) R).Nonempty := ⟨0,by simp [hR.le]⟩
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn hs H.S_cont.abs.continuousOn
  exact ⟨_,abs_nonneg _,fun _ hβ => hv (abs_le.mp hβ)⟩

theorem S_profile : C.Profile D (growth i) (fun β _ => S C D ν β i) := by
  refine ⟨H.S_cont.comp continuous_fst,?_⟩
  intro R hR
  obtain ⟨L,hL,hl⟩ := H.S_bound hR
  exact ⟨L,hL,fun β hβ y _ => (hl β hβ).trans (le_mul_of_one_le_right hL
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))⟩

theorem second_decay (hR : 0 < R) :
    ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ r < 1 ∧ ∀ β, |β| ≤ R → ∀ y ∈ C.visible D,
      ∀ n, |secondSeries C D ν β i y n| ≤ L*r^n*(1+‖y‖)^(growth i) := by
  obtain ⟨W,φ,M,a,T⟩ := H.weight hR
  obtain ⟨B,K,r,hB,hK,hr,hr',ht⟩ := T.oscillation H hR H.second_profile
  obtain ⟨c,J,hc,hJ,hs⟩ := H.tails hR
  let N := exp (((growth i:ℕ):ℝ)^2/c)*J
  let A := (B+B+M*N)+M
  have hM := T.pos
  have hN : 0 < N := by unfold N; positivity
  have hB' := zero_lt_one.trans_le hB
  have hA : 0 < A := by unfold A; positivity
  refine ⟨K*A,r,by positivity,hr,hr',fun β hβ y hy n => ?_⟩
  obtain ⟨b,hb⟩ := ht β hβ n
  have hv : (∫ x, (1+‖x‖)^(growth i) ∂projectedLaw C D ν β i) ≤ N :=
    ((hs β hβ).polynomial hc _).2
  have he := T.mean_bound H hβ (H.second_profile.iterate H n) (by positivity) hb
  rw [H.second_profile.iterate_mean H β n] at he
  have hu := hb y (Cut.visible_mem hy)
  rw [Cut.proj_self hy] at hu
  rw [secondSeries,H.S_eq,Cut.secondMean,← sub_sub_sub_cancel_right _ _ b]
  refine (abs_sub _ _).trans ((add_le_add hu he).trans ?_)
  rw [← mul_add,show K*A*r^n*(1+‖y‖)^(growth i) =
    K*r^n*(A*(1+‖y‖)^(growth i)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht' := le_mul_of_one_le_right (show 0 ≤ B+B+M*N by positivity)
    (one_le_pow₀ (n := growth i) (le_add_of_nonneg_right (norm_nonneg y)))
  unfold A
  linarith only [ht',T.upper _ hβ _ (Cut.visible_mem hy),mul_le_mul_of_nonneg_left hv hM.le]

theorem second_series :
    C.SeriesProfile D (growth i) (fun β => secondSeries C D ν β i) :=
  ⟨fun n => (H.second_profile.iterate H n).sub H.S_profile,fun _ hR => H.second_decay hR⟩

theorem second_summable (β : ℝ) {y : V d} (hy : y ∈ C.visible D) :
    Summable (secondSeries C D ν β i y) := H.second_series.summable β hy

end Support.BranchData
end Whittle
