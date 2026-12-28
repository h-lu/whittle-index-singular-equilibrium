/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RareActions

/-! # Cancellation of both biases under finite stationary laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ} {b : Budget}

theorem mean_sub_constant {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {f : Y → ℝ} (hf : Integrable f μ) (a : ℝ) :
    (∫ y, f y - a ∂μ) = (∫ y, f y ∂μ) - a := by
  rw [integral_sub hf (integrable_const _),integral_const,probReal_univ,one_smul]

theorem Arm.StationaryOccupation.second_loss {ρ : PMF (Pair d)} (H : D.StationaryOccupation b ρ)
    (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D) (he : C.ExactValue D ν b) :
    let β := b.beta C.q
    D.relaxed b.alpha - (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure) -
      (b.t*C.leadOpt D ν β + b.t^2*C.SOpt D ν β) =
      b.t * ∫ z, discrepancyN C D ν .optimum b z.1 z.2 ∂ρ.toMeasure := by
  intro β
  let f := combined C D ν β b.t .optimum
  let g := fun z : Pair d => dot (C.cost D ν) (C.U b z.1 z.2)
  have hi : (∫ z, discrepancyN C D ν .optimum b z.1 z.2 ∂ρ.toMeasure) =
      (∫ z, g z ∂ρ.toMeasure) - C.JOpt D ν β - b.t*C.SOpt D ν β := by
    rw [← H.adjust (fun m => f (C.X b m)) g,
      ← mean_sub_constant (H.onSet.integrable _) _,← mean_sub_constant (H.onSet.integrable _) _]
    apply integral_congr_ae
    filter_upwards [H.feasible] with z hz
    rw [discrepancyN,Trial.PN_count C hS.1 hz]
    rfl
  have ht := (div_eq_iff b.t_pos.ne').mp (h.occupation_loss hS hv he H)
  rw [hi,ht,Cut.leadOpt]
  unfold g β
  ring

theorem Arm.StationaryW.second_loss {π : CountLaw d} (H : D.StationaryW b π)
    (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D) (he : C.ExactValue D ν b) :
    let β := b.beta C.q
    D.relaxed b.alpha - (∫ m, countReward D b m (wCounts b m) ∂π.toMeasure) -
      b.t*C.leadW D ν β - b.t^2*C.SW D ν β =
      b.t * ∫ m, discrepancyN C D ν .priority b m (wCounts b m) ∂π.toMeasure := by
  intro β
  let f := combined C D ν β b.t .priority
  let g := fun m => dot (C.cost D ν) (C.U b m (wCounts b m))
  have hi : (∫ m, discrepancyN C D ν .priority b m (wCounts b m) ∂π.toMeasure) =
      (∫ m, g m ∂π.toMeasure) - C.JW D ν β - b.t*C.SW D ν β := by
    have hj : (∫ m, D.nextW b (fun m => f (C.X b m)) m ∂π.toMeasure) =
        ∫ m, f (C.X b m) ∂π.toMeasure := H.iterate 1 _
    have ha : (∫ m, g m + D.nextW b (fun m => f (C.X b m)) m - f (C.X b m) ∂π.toMeasure) =
        ∫ m, g m ∂π.toMeasure := by
      rw [integral_sub (H.onSet.integrable _) (H.onSet.integrable _),
        integral_add (H.onSet.integrable _) (H.onSet.integrable _),hj,add_sub_cancel_right]
    rw [← ha,← mean_sub_constant (H.onSet.integrable _) _,
      ← mean_sub_constant (H.onSet.integrable _) _]
    apply integral_congr_ae
    filter_upwards [H.onSet.ae] with m hm
    rw [discrepancyN,Trial.PN_count C hS.1 (mem_countSet.mp hm).wip_feasible]
    rfl
  have ht := (div_eq_iff b.t_pos.ne').mp (h.wip_loss hS hv he H)
  rw [hi,ht,Cut.leadW]
  unfold g β
  ring

end Whittle
