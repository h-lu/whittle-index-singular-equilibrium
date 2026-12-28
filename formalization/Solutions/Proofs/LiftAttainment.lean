/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryMean

/-! # Attainment of the second coefficient over all randomized stationary minimizers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {ρ : Measure (V d × V d)} {σ : Selector d}

namespace Cut
def secondMean (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) :=
  ∫ y, C.secondCost D ν β i y ∂projectedLaw C D ν β i

theorem StationaryPair.exact_cost (h : C.StationaryPair D ν β i ρ) (H : BranchData C D ν i)
    (he : ∀ᵐ z ∂ρ, IsLeast (C.linearValues D ν β i (C.proj D z.1))
      (C.d0 D ν β i (C.proj D z.1) z.2)) :
    (∫ z, C.correctionCost D ν β i z ∂ρ) = C.secondMean D ν β i := by
  have hz : (fun z => C.linearGap D ν β i z.1 z.2) =ᵐ[ρ] (fun _ => (0:ℝ)) :=
    he.mono fun _ hx => (H.linearGap_zero _ _ _).mpr hx
  rw [(h.cost_formula H).2,integral_congr_ae hz,integral_zero,add_zero]
  rfl
end Cut

namespace Support.BranchData

theorem lift_mean (H : BranchData C D ν .optimum) (hσ : C.LinearSelects D ν β σ) :
    ∃ ρ ∈ C.occupations D ν β, (∀ᵐ z ∂ρ, z.2 = σ z.1) ∧
      (∫ z, C.optIntegrand D ν β z ∂ρ) = C.secondMean D ν β .optimum := by
  obtain ⟨ρ,hρ,hz⟩ := H.lift hσ
  refine ⟨ρ,hρ,hz,(H.opt_pair hρ).exact_cost H ?_⟩
  filter_upwards [hρ.2.2.1,hz] with z ht he
  rw [he]
  exact (hσ.2 z.1 ht.1).2

theorem optimal_mean (H : BranchData C D ν .optimum) (β : ℝ) :
    C.SOpt D ν β = C.secondMean D ν β .optimum := by
  have ht : IsLeast (C.secondValues D ν β) (C.secondMean D ν β .optimum) := by
    obtain ⟨_,hσ⟩ := H.linear_selector β
    obtain ⟨ρ,hρ,_,he⟩ := H.lift_mean hσ
    refine ⟨⟨ρ,hρ,he⟩,?_⟩
    rintro _ ⟨η,hη,rfl⟩
    have h := H.opt_pair hη
    change _ ≤ ∫ z, C.correctionCost D ν β .optimum z ∂η
    rw [(h.cost_formula H).2]
    exact le_add_of_nonneg_right (integral_nonneg_of_ae
      (h.face.mono fun _ hz => H.linearGap_nonneg hz.2))
  exact ht.csInf_eq

theorem priority_mean (H : BranchData C D ν .priority) (β : ℝ) :
    C.SW D ν β = C.secondMean D ν β .priority := by
  have h := H.priority_pair β
  have he : ∀ᵐ z ∂graphLaw (C.w β) (C.mu D β),
      IsLeast (C.linearValues D ν β .priority (C.proj D z.1))
        (C.d0 D ν β .priority (C.proj D z.1) z.2) := by
    filter_upwards [h.face] with z hz
    have hq : z.2 = C.w β (C.proj D z.1) := hz.2
    refine ⟨⟨_,hz.2,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [hq,show w = C.w β (C.proj D z.1) from hw]
  have hi := (h.cost_formula H).1
  have ha := h.exact_cost H he
  unfold graphLaw at hi ha
  rw [integral_map (measurable_id.prodMk (C.w_measurable β)).aemeasurable
    hi.aestronglyMeasurable] at ha
  exact ha

variable (H : BranchData C D ν i)
include H

theorem S_eq (β : ℝ) : S C D ν β i = C.secondMean D ν β i := by
  cases i with
  | priority => exact H.priority_mean β
  | optimum => exact H.optimal_mean β

theorem S_cont : Continuous (fun β => S C D ν β i) := by
  simp_rw [H.S_eq]
  exact H.second_profile.stationary_cont H

theorem linear_formula (β : ℝ) : C.LinearFormula D ν β i (S C D ν β i) := by
  have hi := H.invariant β
  exact ⟨fun _ hy => ⟨fun x => (H.row_profile x).summable β hy,
    H.cross_int β _,H.least β hy⟩,_,hi,fun _ h => H.invariant_unique h hi,
    H.second_profile.stationary_int H β,H.S_eq β⟩

end Support.BranchData

theorem Proofs.lifting : LiftingGoal := by
  intro d D C ν H β
  refine ⟨fun _ h => (H.opt_pair h).projection,fun _ hσ => ?_⟩
  obtain ⟨ρ,hρ,hz,he⟩ := H.lift_mean hσ
  exact ⟨ρ,hρ,hz,(H.optimal_mean β).trans he.symm⟩

end Whittle
