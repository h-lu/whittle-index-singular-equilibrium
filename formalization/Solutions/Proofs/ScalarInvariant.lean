/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScalarRecursion
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Uniqueness among all invariant probability measures without a moment assumption -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

variable {β L M : ℝ} {f : ℝ → ℝ} {p q : Measure ℝ}

theorem invariant_test (h : invariant β p) (hf : Continuous f) (hi : Integrable f p) :
    Integrable (Q β f) p ∧ ∫ x, Q β f x ∂p = ∫ x, f x ∂p := by
  have := h.1
  let F := fun x : ℝ × ℝ => move β x.1 + sigma*x.2
  have hm : Measurable F := ((move_cont β).measurable.comp measurable_fst).add (by fun_prop)
  have hF : (p.prod normal).map F = p := h.2
  have ht : Integrable (fun z => f (F z)) (p.prod normal) :=
    (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp (hF.symm ▸ hi)
  refine ⟨ht.integral_prod_left,?_⟩
  conv_rhs => rw [← hF,integral_map hm.aemeasurable hf.aestronglyMeasurable,integral_prod _ ht]
  rfl

theorem invariant_limit (h : invariant β p) (hl : LineLip f L) (hf : ∀ x, |f x| ≤ M) :
    Tendsto (fun n : ℕ => (Q β)^[n] f 0) atTop (𝓝 (∫ x, f x ∂p)) := by
  have := h.1
  let g := fun n : ℕ => (Q β)^[n] f
  have he (n) : Integrable (g n) p ∧ ∫ x, g n x ∂p = ∫ x, f x ∂p := by
    induction n with
    | zero =>
      exact ⟨(integrable_const M).mono' hl.continuous.aestronglyMeasurable
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hf x)),rfl⟩
    | succ n ih =>
      have hh := invariant_test h (hl.steps β n).continuous ih.1
      simp only [g,Function.iterate_succ_apply']
      exact ⟨hh.1,hh.2.trans ih.2⟩
  have ht : Tendsto (fun n : ℕ => ∫ x, g n x - g n 0 ∂p) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M+M)
    · intro n
      exact ((he n).1.sub (integrable_const _)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
        ((abs_sub _ _).trans (add_le_add (Q_bound β hf n x) (Q_bound β hf n 0)))
    · filter_upwards with x
      have he' := ((tendsto_pow_atTop_nhds_zero_of_lt_one d_pos.le d_lt).const_mul L).mul_const |x-0|
      rw [mul_zero,zero_mul] at he'
      exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le
        ((hl.steps β n).bound x 0)) he'
  simp_rw [mean_sub_constant (he _).1,(he _).2,integral_zero] at ht
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds (x := ∫ x, f x ∂p)).sub ht

theorem invariant_unique (hp : invariant β p) (hq : invariant β q) : p = q := by
  let P : ProbabilityMeasure ℝ := ⟨p,hp.1⟩
  let Q' : ProbabilityMeasure ℝ := ⟨q,hq.1⟩
  have ht : Tendsto (fun _ : ℕ => P) atTop (𝓝 Q') := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro φ ⟨A,hA⟩ ⟨K,hK⟩
    have hl : LineLip φ K := ⟨K.coe_nonneg,fun x y => by
      simpa only [Real.dist_eq] using hK.dist_le_mul x y⟩
    have hm (x) : |φ x| ≤ A+|φ 0| := by
      have he := hA x 0
      rw [Real.dist_eq] at he
      linarith only [he,abs_sub_abs_le_abs_sub (φ x) (φ 0)]
    change Tendsto (fun _ : ℕ => ∫ x, φ x ∂p) atTop (𝓝 (∫ x, φ x ∂q))
    rw [tendsto_nhds_unique (invariant_limit hp hl hm) (invariant_limit hq hl hm)]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds ht)

theorem mu_invariant (β : ℝ) : invariant β (mu β) :=
  Classical.epsilon_spec ⟨_,high_invariant β⟩

instance mu_prob (β : ℝ) : IsProbabilityMeasure (mu β) := (mu_invariant β).1

theorem scalar_projection (β : ℝ) :
    (cut.mu arm β).map coord = (mu β).prod rowNoise := by
  rw [← invariant_unique (high_invariant β) (mu_invariant β)]
  exact split_law β

theorem marginal (β : ℝ) :
    (cut.mu arm β).map (dot cut.H) = mu β := by
  have h := congrArg Measure.fst (scalar_projection β)
  rw [Measure.fst_prod,Measure.fst,Measure.map_map measurable_fst coord_cont.measurable] at h
  rw [H_high,show dot (e (d:=4) 0) = Prod.fst ∘ coord from funext (e_dot 0)]
  exact h

theorem shortage (β : ℝ) : 0 < mu β {z | z < β} := by
  change 0 < mu β (Set.Iio β)
  rw [← marginal β,Measure.map_apply (dot_continuous _).measurable measurableSet_Iio]
  exact ((Proofs.lemma_4_2 _ _ _ standard singular uniform).1 β).2.2.2

theorem mu_first (β : ℝ) : Integrable id (mu β) := by
  rw [← marginal β,integrable_map_measure (by fun_prop) (dot_continuous _).aemeasurable]
  exact integrable_dot (singular.mu_first standard uniform β) cut.H

theorem excess_int (β : ℝ) : Integrable (excess β) (mu β) := (excess_lip β).comp (mu_first β)

end Variance
end Whittle
