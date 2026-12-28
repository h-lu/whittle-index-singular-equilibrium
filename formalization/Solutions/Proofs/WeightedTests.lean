/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProjectedNoise
public import Solutions.Proofs.QuadraticIntegral

/-! # Integration of tests with a linearly weighted difference bound -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X : Ω → E} {Y : Ω → F} {A B K : ℝ}

theorem SqBound.affine [IsProbabilityMeasure P] (hx : SqBound P X (K^2)) (hk : 0 ≤ K)
    (hy : AEStronglyMeasurable Y P) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ x, ‖Y x‖ ≤ A+B*‖X x‖) : SqBound P Y ((2*(A+B*K))^2) := by
  have hi : Integrable (fun x => A^2 + B^2 * ‖X x‖^2) P :=
    (integrable_const _).add (hx.1.const_mul _)
  apply dominate hy (hi.const_mul 2)
  · filter_upwards with x
    refine (pow_le_pow_left₀ (norm_nonneg _) (he x) 2).trans ?_
    nlinarith only [sq_nonneg (A-B*‖X x‖)]
  · rw [integral_const_mul,integral_add (integrable_const _) (hx.1.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul]
    have hq := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg B)
    nlinarith only [hq,sq_nonneg A,sq_nonneg (B*K),mul_nonneg ha (mul_nonneg hb hk)]

theorem SqBound.pair {f g : Ω → ℝ} (hf : SqBound P f (A^2)) (hg : SqBound P g (B^2))
    (hm : AEStronglyMeasurable f P) (hn : AEStronglyMeasurable g P)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Integrable (fun x => f x*g x) P ∧ (∫ x, f x*g x ∂P) ≤ A*B := by
  simp only [SqBound,Real.norm_eq_abs,sq_abs] at hf hg
  have hf' := (memLp_two_iff_integrable_sq hm).mpr hf.1
  have hg' := (memLp_two_iff_integrable_sq hn).mpr hg.1
  exact ⟨hf'.integrable_mul hg',(le_abs_self _).trans (integral_pair_le hf' hg' ha hb hf.2 hg.2)⟩

variable {d : ℕ} {g : V d → ℝ} {x y : Ω → V d}

structure WeightedTest (g : V d → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  cont : Continuous g
  growth : ∀ x, |g x| ≤ K*(1+‖x‖)
  diff : ∀ x y, |g x-g y| ≤ K*(1+‖x‖+‖y‖)*‖x-y‖

theorem WeightedTest.bound [IsProbabilityMeasure P] (hg : WeightedTest g K)
    (hm : Measurable x) (hn : Measurable y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : SqBound P (fun z => x z - y z) (A^2)) (hy : SqBound P y (B^2))
    (hix : Integrable (fun z => g (x z)) P) (hiy : Integrable (fun z => g (y z)) P) :
    |(∫ z, g (x z) ∂P) - ∫ z, g (y z) ∂P| ≤ K * (2*(1+2*B)*A + A^2) := by
  let U := fun z => 1+2*‖y z‖
  let V := fun z => ‖x z-y z‖
  have hu : SqBound P U ((2*(1+2*B))^2) :=
    hy.affine hb (by unfold U; fun_prop) one_pos.le (by norm_num)
      (fun z => by simp [U,abs_of_nonneg (show 0 ≤ 1+2*‖y z‖ by positivity)])
  have hv : SqBound P V (A^2) := by simpa only [V,SqBound,norm_norm] using hd
  obtain ⟨hi,he⟩ := hu.pair hv (by unfold U; fun_prop) (by unfold V; fun_prop)
    (by positivity) ha
  have hj : Integrable (fun z => V z ^ 2) P := hd.1
  have hk : Integrable (fun z => U z*V z + V z^2) P := hi.add hj
  rw [← integral_sub hix hiy,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hix.sub hiy).norm (hk.const_mul K) ?_).trans ?_)
  · intro z
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    refine (hg.diff _ _).trans ?_
    have hx : ‖x z‖ ≤ ‖x z-y z‖ + ‖y z‖ :=
      by simpa only [sub_add_cancel] using norm_add_le (x z-y z) (y z)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hg.nonneg
    unfold U V
    nlinarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (x z-y z))]
  · rw [integral_const_mul,integral_add hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add he hd.2) hg.nonneg

end Whittle
