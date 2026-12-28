/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FinitePhases
public import Solutions.Proofs.Binomial

/-! # Splitting off one category in the exact finite law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Quantile
namespace Fourier
variable {d : ℕ} {p q : V d} {a : unitInterval} {i : State d} {n : ℕ} {k : ℝ → ℕ}

theorem phase_count (v t : V d) (a : unitInterval) {j n : ℕ} (hj : j ≤ n) :
    phase t (offset n a j • v) =
      phase t ((1 - (a : ℝ)) • v)^j * phase t ((-(a : ℝ)) • v)^(n-j) := by
  rw [← phase_nsmul,← phase_nsmul,← phase_add,smul_smul,smul_smul,← add_smul]
  rw [Nat.cast_sub hj]
  congr 2
  unfold offset
  ring

theorem binomial_cf (v t : V d) (a : unitInterval) (n : ℕ) (c : ℂ) :
    (∫ j, phase t (offset n a j • v) * c^(n-j) ∂binomial n a) =
      ((a : ℝ) * phase t ((1 - (a : ℝ)) • v) +
      (1 - (a : ℝ) : ℂ) * (phase t ((-(a : ℝ)) • v) * c))^n := by
  rw [integral_binomial,show Iic n = range (n+1) by ext j; simp,add_pow]
  refine sum_congr rfl fun j hj => ?_
  rw [phase_count v t a (Nat.le_of_lt_succ (mem_range.mp hj)),Complex.real_smul]
  push_cast
  simp only [mul_pow]
  ring

theorem measurable_select {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {K : A → ℕ} (hK : Measurable K) {F : ℕ → A → B} (hF : ∀ j, Measurable (F j)) :
    Measurable (fun x => F (K x) x) := by
  intro s hs
  rw [show (fun x => F (K x) x) ⁻¹' s = ⋃ j, K ⁻¹' {j} ∩ F j ⁻¹' s by
    ext x
    simp]
  exact MeasurableSet.iUnion fun j =>
    (hK (measurableSet_singleton _)).inter (hF j hs)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → V d}

def split (n : ℕ) (a : unitInterval) (k : ℝ → ℕ) (v : V d) (F : ℕ → Ω → V d)
    (z : ℝ × Ω) := offset n a (k z.1) • v + F (n - k z.1) z.2

theorem split_meas (a : unitInterval) (n : ℕ) (hk : Measurable k) (v : V d)
    (hf : ∀ j, Measurable (F j)) : Measurable (split n a k v F) := by
  have hm : Measurable (fun z : ℝ × Ω => k z.1) := hk.comp measurable_fst
  exact (((Measurable.of_discrete (f := offset n a)).comp hm).smul measurable_const).add
    (measurable_select hm (F := fun j z => F (n-j) z.2) fun j => (hf _).comp measurable_snd)

theorem split_law [IsProbabilityMeasure μ] (hp : simplex p) (hq : simplex q)
    (he : p = (a : ℝ) • e i + (1 - (a : ℝ)) • q) (hk : Ordered n a k)
    (hf : ∀ j, Measurable (F j)) (hl : ∀ j, μ.map (F j) = categoryLaw q j) :
    (normal.prod μ).map (split n a k (e i - q) F) = categoryLaw p n := by
  have := category_prob hp n
  have hm := split_meas a n hk.mono.measurable (e i - q) hf
  apply test_eq hm
  intro t
  rw [integral_prod _ (phase_int hm t),category_cf hp,single_mix q t i _ he,← binomial_cf]
  rw [← hk.law,integral_map hk.mono.measurable.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  simp only [split,phase_add]
  rw [integral_const_mul,← cf_map (hf _),hl,category_cf hq]

end Fourier
end Whittle
