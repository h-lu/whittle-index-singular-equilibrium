/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeakOperations
public import Solutions.Proofs.LawAverages

/-! # Weak limits of occupations with a closed graph and a first moment bound -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → Measure E} {μ : Measure E} {s : Set E} {M : ℝ}

theorem WeakL.closed (h : WeakL P μ) (hs : IsClosed s) (hp : ∀ i, ∀ᵐ x ∂P i, x ∈ s) :
    ∀ᵐ x ∂μ, x ∈ s := by
  have := h.1
  have := h.2.1 0
  have hn : s.Nonempty := (hp 0).exists
  let f (x : E) := min (Metric.infDist x s) 1
  have hc : Continuous f := (Metric.continuous_infDist_pt s).min continuous_const
  have he (x) : f x = 0 ↔ x ∈ s := by
    rw [hs.mem_iff_infDist_zero hn]
    exact ⟨fun ht => ((min_eq_iff.mp ht).resolve_right fun h => one_ne_zero h.1).1,
      fun ht => by unfold f; rw [ht,min_eq_left zero_le_one]⟩
  have hi (i) : Integrable f (P i) := by
    convert (integrable_zero E ℝ (μ := P i)).congr ((hp i).mono fun x hx => (he x).mpr hx |>.symm)
  have hb (i) : ∫ x, f x ∂P i ≤ 0 := by
    rw [← integral_zero E ℝ (μ := P i)]
    exact (integral_congr_ae ((hp i).mono fun x hx => (he x).mpr hx)).le
  have h0 (x) : 0 ≤ f x := le_min Metric.infDist_nonneg zero_le_one
  have hq := weak_lower h hc h0 le_rfl hi hb
  have hf := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h0) hq.1).mp
    (le_antisymm hq.2 (integral_nonneg h0))
  exact hf.mono fun x hx => (he x).mp hx

theorem meanLaw_compact [ProperSpace E] [SecondCountableTopology E]
    (hp : ∀ i, IsProbabilityMeasure (P i))
    (hM : 0 ≤ M) (hi : ∀ i, Integrable (fun x => ‖x‖) (P i) ∧ ∫ x, ‖x‖ ∂P i ≤ M) :
    ∃ (φ : ℕ → ℕ) (μ : Measure E), StrictMono φ ∧ WeakL (meanLaw P ∘ φ) μ ∧
      Integrable (fun x => ‖x‖) μ ∧ ∫ x, ‖x‖ ∂μ ≤ M := by
  have hb (n) : Integrable (fun x => ‖x‖) (meanLaw P n) ∧ ∫ x, ‖x‖ ∂meanLaw P n ≤ M := by
    obtain ⟨ht,he⟩ := meanLaw_int n (fun i => (hi i).1)
    refine ⟨ht,?_⟩
    rw [he,one_div,inv_mul_le_iff₀ (by positivity)]
    simpa using Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => (hi i).2)
  have ht : IsTightMeasureSet (Set.range (meanLaw P)) := by
    apply tight_first (M := M)
    rintro _ ⟨i,rfl⟩
    have := meanLaw_prob hp i
    exact ⟨inferInstance,hb i⟩
  obtain ⟨φ,μ,hφ,hw⟩ := tight_subseq (meanLaw_prob hp) ht
  exact ⟨φ,μ,hφ,hw,weak_lower hw continuous_norm norm_nonneg hM
    (fun _ => (hb _).1) (fun _ => (hb _).2)⟩

end Whittle
