/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BinomialFlux
public import Solutions.Proofs.NormalOrder

/-! # Mass and centered moments of normal quantile bins -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Set
namespace Quantile
variable {n : ℕ} {p : unitInterval} {k : ℝ → ℕ}

structure Ordered (n : ℕ) (p : unitInterval) (k : ℝ → ℕ) : Prop where
  pos : 0 < (p : ℝ)
  lt : (p : ℝ) < 1
  mono : Monotone k
  le : ∀ t, k t ≤ n
  law : normal.map k = binomial n p

def X (n : ℕ) (p : unitInterval) (k : ℝ → ℕ) (t : ℝ) := offset n p (k t)
def Velo (n : ℕ) (p : unitInterval) (k : ℝ → ℕ) (t : ℝ) := (weight n p (k t))⁻¹

namespace Ordered
variable (h : Ordered n p k)
include h

theorem int (f : ℕ → ℝ) : Integrable (fun t => f (k t)) normal := by
  have hi : Integrable f (normal.map k) := by rw [h.law]; exact integrable_binomial _
  exact hi.comp_measurable h.mono.measurable

theorem test (f : ℕ → ℝ) :
    (∫ t, f (k t) ∂normal) = ∫ i, f i ∂binomial n p := by
  rw [← h.law,integral_map h.mono.measurable.aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable]

theorem test_set (s : Set ℕ) (f : ℕ → ℝ) :
    (∫ t in k ⁻¹' s, f (k t) ∂normal) = ∫ i in s, f i ∂binomial n p := by
  rw [← h.law,setIntegral_map (Set.to_countable s).measurableSet
    (Measurable.of_discrete (f := f)).aestronglyMeasurable h.mono.measurable.aemeasurable]

theorem x_mean : (∫ t, X n p k t ∂normal) = 0 :=
  (h.test (offset n p)).trans (centered n p)

theorem x_sq : (∫ t, (X n p k t)^2 ∂normal) = n * (p : ℝ) * (1-p) :=
  (h.test fun i => (offset n p i)^2).trans (second n p)

theorem x_mem : MemLp (X n p k) 2 normal := by
  apply (memLp_two_iff_integrable_sq (h.int (offset n p)).aestronglyMeasurable).mpr
  exact h.int (fun i => (offset n p i)^2)

theorem v_int : Integrable (Velo n p k) normal :=
  h.int (fun i => (weight n p i)⁻¹)

theorem v_pos (t : ℝ) : 0 < Velo n p k t :=
  inv_pos.mpr (weight_pos n p h.pos h.lt (h.le t))

theorem v_area {i : ℕ} (hi : i ≤ n + 1) :
    (∫ t in k ⁻¹' Iio i, Velo n p k t ∂normal) = i := by
  rw [show Velo n p k = (fun t => (weight n p (k t))⁻¹) from rfl,
    h.test_set _ (fun j => (weight n p j)⁻¹),← integral_indicator measurableSet_Iio,
    integral_weight]
  have he : (i : ℝ) = ∑ _j ∈ Finset.range i, (1 : ℝ) := by simp
  rw [he]
  symm
  trans ∑ j ∈ Finset.range i, weight n p j * (Iio i).indicator (fun j => (weight n p j)⁻¹) j
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [indicator_of_mem (mem_Iio.mpr hj'),
      mul_inv_cancel₀ (weight_pos n p h.pos h.lt (by omega : j ≤ n)).ne']
  · apply Finset.sum_subset (Finset.range_mono hi)
    intro j _ hj
    rw [indicator_of_notMem (show j ∉ Iio i from fun h => hj (Finset.mem_range.mpr h)),mul_zero]

end Ordered
end Quantile
end Whittle
