/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CrossMoment

/-! # Uniform square cost for the ordered binomial and normal coupling -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Quantile
variable {n : ℕ} {p : unitInterval} {k : ℝ → ℕ} {s : ℝ}

theorem Ordered.cost (h : Ordered n p k) (hs : 0 < s) (hq : s^2 = n * (p : ℝ) * (1-p)) :
    Integrable (fun x => (X n p k x - s*x)^2) normal ∧
    (∫ x, (X n p k x - s*x)^2 ∂normal) ≤ 9/4 := by
  have hm : MemLp (fun x => X n p k x - s*x) 2 normal :=
    h.x_mem.sub (IsGaussian.memLp_two_id.const_mul s)
  have ht := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hv : Integrable (fun x => x^2) normal :=
    (memLp_two_iff_integrable_sq (measurable_id'.aestronglyMeasurable)).mp
      IsGaussian.memLp_two_id
  have hi : Integrable (fun x => X n p k x * Y n p k x + s^2*x^2) normal :=
    h.xy.1.add (hv.const_mul _)
  have hj : Integrable (fun x => x * Y n p k x + X n p k x * x) normal :=
    h.gy.1.add h.xg.1
  have hl : Integrable (fun x => X n p k x * Y n p k x + s^2*x^2 -
      s*(x * Y n p k x + X n p k x * x)) normal := hi.sub (hj.const_mul _)
  have hb : Integrable (fun x => 2*(X n p k x * Y n p k x + s^2*x^2 -
      s*(x * Y n p k x + X n p k x * x)) + 1/4) normal :=
    (hl.const_mul _).add (integrable_const _)
  refine ⟨ht,(integral_mono ht hb ?_).trans ?_⟩
  · intro x
    have hd := pow_le_pow_left₀ (abs_nonneg _) (h.close x) 2
    rw [sq_abs] at hd
    dsimp only
    nlinarith only [hd,sq_nonneg (Y n p k x - s*x)]
  · rw [integral_add (hl.const_mul 2) (integrable_const _),integral_const_mul,
      integral_sub hi (hj.const_mul _),integral_add h.xy.1 (hv.const_mul _),
      integral_const_mul,integral_const_mul,integral_add h.gy.1 h.xg.1,
      normal_second,integral_const,probReal_univ,one_smul,mul_one]
    linarith only [h.mixed hs hq]

def scale (n : ℕ) (p : unitInterval) := Real.sqrt (n*(p : ℝ)*(1-p))

theorem scale_sq (n : ℕ) (p : unitInterval) : (scale n p)^2 = n*(p : ℝ)*(1-p) :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) p.2.1) (sub_nonneg.mpr p.2.2))

theorem ordered_count (n : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    ∃ k : ℝ → ℕ, Ordered n p k ∧
      Integrable (fun x => (X n p k x - scale n p*x)^2) normal ∧
      (∫ x, (X n p k x - scale n p*x)^2 ∂normal) ≤ 9/4 := by
  obtain ⟨k,hm,hle,hl⟩ := realize (range_law n p)
  have h : Ordered n p k := ⟨hp,hq,hm,hle,hl⟩
  refine ⟨k,h,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have he : k = fun _ => 0 := funext fun x => Nat.eq_zero_of_le_zero (hle x)
    norm_num [X,offset,he,scale]
  exact h.cost (Real.sqrt_pos.mpr (mul_pos (mul_pos (by positivity) hp) (sub_pos.mpr hq)))
    (scale_sq n p)

end Quantile

open Quantile

theorem Proofs.binomial : BinomialGoal := by
  intro p hp hq
  refine ⟨9/4,by norm_num,?_⟩
  intro n _
  obtain ⟨k,h,hi,hb⟩ := ordered_count n p hp hq
  let W : ℝ → ℕ × ℝ := fun x => (k x,x)
  have hw : Measurable W := h.mono.measurable.prodMk measurable_id
  let g := fun z : ℕ × ℝ => ((z.1 : ℝ) - n * (p : ℝ) - scale n p * z.2)^2
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨normal.map W,⟨by rw [Measure.map_apply hw MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩,?_,?_,
    (integrable_map_measure hg.aestronglyMeasurable hw.aemeasurable).mpr hi,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst hw]
    exact h.law
  · rw [Measure.snd,Measure.map_map measurable_snd hw]
    exact Measure.map_id
  · change (∫ z, g z ∂normal.map W) ≤ _
    rw [integral_map hw.aemeasurable hg.aestronglyMeasurable]
    exact hb

end Whittle
