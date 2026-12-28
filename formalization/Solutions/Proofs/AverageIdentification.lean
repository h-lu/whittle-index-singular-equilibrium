/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SelectorStability

/-! # Matching upper and lower expected averages and identifying the scalar -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {g : V d → ℝ}
    {ν β K J : ℝ} {ρ : ControlLaw d} {x : V d}

namespace Candidate
variable (H : C.Candidate D ν β K J g) (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
include H hS hs

theorem real_limit (ha : C.Admissible D β x ρ) (hm : C.Minimizing D ν J g ρ) :
    C.Moments D β x ρ ∧ Tendsto (C.realAverage D ν ρ) atTop (𝓝 J) := by
  obtain ⟨L,M,r,hd⟩ := H.stable hS hs
  have hi := hd.moments ha hm
  obtain ⟨S,_,he⟩ := hd.bounded_states hS.1 hi hm
  refine ⟨hi,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := |g x|+K*S)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₀ : (0:ℝ) < n := by positivity
  have ht : C.realAverage D ν ρ n - J = (g x - meanState ρ g n)/n := by
    change C.totals D ν ρ n / (n:ℝ) - J = _
    field_simp
    linarith only [hi.exact_cost H.normal hm n]
  rw [ht,Real.norm_eq_abs,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_right
    ((hi.test_bound H.normal n).trans (mul_le_mul_of_nonneg_left (he n) H.normal.lip.pos)) _)) h₀.le

theorem average (ha : C.Admissible D β x ρ) (hm : C.Minimizing D ν J g ρ) :
    0 ≤ J ∧ Tendsto (C.average D ν ρ) atTop (𝓝 (ENNReal.ofReal J)) := by
  obtain ⟨hi,ht⟩ := H.real_limit hS hs ha hm
  refine ⟨ge_of_tendsto' ht ?_,(ENNReal.tendsto_ofReal ht).congr' ?_⟩
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun i _ => ha.stage_nonneg hs i) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hi.average_eq hs hn).symm

include h

omit hs in
theorem attain (hx : x ∈ tangent d) :
    ∃ ρ, C.Admissible D β x ρ ∧ C.Minimizing D ν J g ρ := by
  obtain ⟨σ,hσ,he⟩ := H.normal.equation.selector h hS.1 one_pos.le H.normal.lip
    H.normal.convex ⟨H.normal.lip.pos,fun x y => by
      simp only [add_sub_add_left_eq_sub]
      exact H.normal.lip.bound _ _⟩
  obtain ⟨ρ,ha,hf⟩ := (Decision.selector_law h hS.1 hx hσ (fun y hy => (he y hy).1)).exists
  refine ⟨ρ,ha,?_⟩
  intro n
  filter_upwards [(ha.2.2 n).1,hf n] with ω hw hω
  rw [hω]
  exact (he _ hw.1).2

theorem costs (hx : x ∈ tangent d) :
    0 ≤ J ∧ C.infUpper D ν β x = ENNReal.ofReal J ∧
      C.infLower D ν β x = ENNReal.ofReal J := by
  obtain ⟨ρ,ha,hm⟩ := H.attain h hS hx
  obtain ⟨hj,ht⟩ := H.average hS hs ha hm
  refine ⟨hj,le_antisymm (iInf_le_of_le ρ (iInf_le_of_le ha ht.limsup_eq.le)) ?_,
    le_antisymm (iInf_le_of_le ρ (iInf_le_of_le ha ht.liminf_eq.le)) ?_⟩
  · exact le_iInf fun _ => le_iInf fun ha =>
      (ha.lower_average hS hs H.normal).trans (liminf_le_limsup)
  · exact le_iInf fun _ => le_iInf fun ha => ha.lower_average hS hs H.normal

theorem identify : C.JOpt D ν β = J := by
  obtain ⟨hj,hu,_⟩ := H.costs h hS hs (tangent d).zero_mem
  rw [JOpt,hu,ENNReal.toReal_ofReal hj]

end Candidate

theorem TrackingData.optimal (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (β : ℝ) :
    C.Candidate D ν β T.K (C.JOpt D ν β) (C.v D ν β) := by
  obtain ⟨J,H⟩ := T.v_candidate h hS hs β
  exact (H.identify h hS hs).symm ▸ H

end Cut
end Whittle
