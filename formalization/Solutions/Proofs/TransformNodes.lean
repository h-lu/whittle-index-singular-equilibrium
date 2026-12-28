/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ArrayBounds

/-! # The exact lattice term and second derivative array under Fourier transformation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
open scoped FourierTransform
namespace Support.Lattice.Roots
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}
    (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)

theorem read_meas (R : Roots d k) : Measurable R.coordinates := R.readMap.continuous.measurable

include hS in
theorem retained_int (R : Roots d k) (C : Cut d) (b : Budget) (m l : Counts d) :
    Integrable (R.truncatedCF C D b m l) := by
  have := (Trial.part_centered C hS.1 b m l false).1
  have : IsProbabilityMeasure ((partLaw C D b m l false).map R.coordinates) :=
    ⟨by rw [Measure.map_apply R.read_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have := box_finite k b.t
  have hc : Continuous (R.retainedCF C D b m l) := cont_scaled _
  have hi : IntegrableOn (R.retainedCF C D b m l) (box b.t) :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun s => norm_charFun_le_one _)
  exact hi.integrable_indicator (measurable_box _ _)

include hR hS h
theorem Valid.retained_node (b : Budget) (m l : Counts d) {z} (hz : z ∈ R.nodes C D b m l) :
    𝓕 (R.truncatedCF C D b m l) z =
      (↑(((partLaw C D b m l false).map R.coordinates).real {z} / b.t^k):ℂ) := by
  have := (Trial.part_centered C hS.1 b m l false).1
  have hp : ∀ᵐ x ∂(partLaw C D b m l false).map R.coordinates, x ∈ R.nodes C D b m l := by
    rw [ae_map_iff (p := fun x => x ∈ R.nodes C D b m l) R.read_meas.aemeasurable (Set.countable_range _).measurableSet]
    exact (hR.support hS h b m l).mono fun _ hx => hx.2
  rw [transform,exact_inversion hp hz,← integral_indicator (measurable_box _ _)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ box b.t <;> simp [truncatedCF,retainedCF,hs]

theorem Valid.second_rep (hφ : R.density C D φ) (w : V d) :
    Rep (R.normalCF C D) (fun s => secondFactor C D w (R.freq s))
      (secondDensity φ (Terms.second R C D w)) :=
  (Rep.sum (fun j => Terms.rep hR hS h hφ (Terms.second R C D w j))).congr
    (Terms.eval_second _ _ _ _) (fun _ => rfl)

theorem Valid.approx_node (hφ : R.density C D φ) (t : ℝ) (x u : V d) :
    Integrable (R.approxCF C D t (x-u)) ∧ ∀ z,
    𝓕 (R.approxCF C D t (x-u)) z = (↑(φ z + t*firstDensity C D R φ x u z +
      t^2*secondDensity φ (Terms.second R C D (x-u)) z):ℂ) := by
  have ht := ((Rep.one hR hS h hφ).add ((hR.first_rep hS h hφ x u).mul t)).add
    ((hR.second_rep hS h hφ (x-u)).mul (t^2))
  rw [Rep] at ht
  simp only [Complex.ofReal_pow] at ht
  exact ht

end Support.Lattice.Roots
end Whittle
