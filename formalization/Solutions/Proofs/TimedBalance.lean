/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Epoch

/-! # Stationary tests for ordinary times, with timer transitions included -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {r : ℝ} {h : ℕ} {ρ : TimedLaw d} {T : Table d}
namespace Timed

def advance (C : Cut d) (D : Arm d) (b : Budget) (r : ℝ) (h : ℕ) (T : Table d)
    (f : Obs d → ℝ) (z : Obs d) :=
  countNext D b (fun m => f (after C b r h z.1 z.2,m)) (z.2,T z.1 z.2)

theorem advance_eq (C : Cut d) (D : Arm d) (b : Budget) (r : ℝ) (T : Table d)
    (f : Obs d → ℝ) {z : Obs d} (hz : z ∈ carrier d b h) :
    (∑ w ∈ carrier d b h, weight C D b r h T z w * f w) = advance C D b r h T f z := by
  have hk := after_lt C b r (mem_carrier.mp hz).1 z.2
  rw [carrier,sum_product,sum_comm]
  simp [weight,ite_mul,hk,advance,countNext]

theorem advance_const (hD : D.Stochastic) (H : ValidTable C b σ r h T)
    {z : Obs d} (hz : z ∈ carrier d b h) (g : ℕ → ℝ) :
    advance C D b r h T (fun w => g w.1) z = g (after C b r h z.1 z.2) := by
  obtain ⟨hk,hm⟩ := mem_carrier.mp hz
  simp only [advance,countNext,← sum_mul,Arm.count_sum hD (H.feasible hk hm),one_mul]

end Timed

open Timed
namespace Support.TimedInvariant
variable (H : TimedInvariant C D b r h T ρ)
include H

theorem onSet : OnSet ρ (carrier d b h) := fun z hz => mem_carrier.mpr (H.1 z hz)

theorem test (f : Obs d → ℝ) :
    (∫ z, f z ∂ρ.toMeasure) = ∫ z, advance C D b r h T f z ∂ρ.toMeasure := by
  have he (w : Obs d) : (ρ w).toReal =
      ∑ z ∈ carrier d b h, (ρ z).toReal * weight C D b r h T z w :=
    (H.2 w.1 w.2).trans (H.onSet.tsum (fun z => weight C D b r h T z w))
  rw [H.onSet.real,H.onSet.real]
  conv_lhs => arg 2; ext w; rw [he]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun z hz => by rw [← mul_sum,advance_eq C D b r T f hz]

theorem count_balance (f : Counts d → ℝ) :
    (∫ z, f z.2 ∂ρ.toMeasure) = ∫ z, countNext D b f (z.2,T z.1 z.2) ∂ρ.toMeasure :=
  H.test (fun z => f z.2)

theorem timer_balance (hD : D.Stochastic) (hv : ValidTable C b σ r h T) (g : ℕ → ℝ) :
    (∫ z, g z.1 ∂ρ.toMeasure) = ∫ z, g (after C b r h z.1 z.2) ∂ρ.toMeasure := by
  rw [H.test (fun z => g z.1)]
  exact integral_congr_ae (H.onSet.ae.mono fun z hz => advance_const hD hv hz g)

theorem project (hv : ValidTable C b σ r h T) :
    ∃ p, D.StationaryOccupation b p ∧ ∀ g : Pair d → ℝ,
      (∫ z, g z ∂p.toMeasure) = ∫ z, g (z.2,T z.1 z.2) ∂ρ.toMeasure := by
  let F := fun z : Obs d => (z.2,T z.1 z.2)
  let p := ρ.map F
  have hp : OnSet p (pairSet d b) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact mem_pairSet.mpr (hv.feasible (H.1 _ hz).1 (H.1 _ hz).2)
  have he (g : Pair d → ℝ) : (∫ z, g z ∂p.toMeasure) = ∫ z, g (F z) ∂ρ.toMeasure := by
    rw [show p.toMeasure = ρ.toMeasure.map F from (PMF.toMeasure_map F ρ (measurable_of_countable _)).symm,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨p,stationary_iff.mpr ⟨hp,?_⟩,he⟩
  intro m
  let f := fun k => if k = m then (1:ℝ) else 0
  rw [← hp.real (fun z => f z.1 - countNext D b f z),he,
    integral_sub (H.onSet.integrable _) (H.onSet.integrable _)]
  exact sub_eq_zero.mpr (H.count_balance f)

end Support.TimedInvariant
end Whittle
