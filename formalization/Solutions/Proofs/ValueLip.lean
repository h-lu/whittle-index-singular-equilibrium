/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Tracking
public import Solutions.Proofs.GaussianFeedback
public import Solutions.Proofs.SubtractCommon

/-! # Lipschitz values under Gaussian translation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {D : Arm d} {C : Cut d} {g f : V d → ℝ}
    {K L a : ℝ} {x y : V d}

structure ValueLip (g : V d → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  bound : ∀ x y, |g x-g y| ≤ K*‖x-y‖

namespace ValueLip

theorem lip (hg : ValueLip g K) : LipschitzWith ⟨K,hg.pos⟩ g :=
  lipschitzWith_iff_norm_sub_le.mpr (fun x y => by rw [Real.norm_eq_abs]; exact hg.bound x y)

theorem cont (hg : ValueLip g K) : Continuous g := hg.lip.continuous

theorem sub_const (hg : ValueLip g K) (a : ℝ) :
    ValueLip (fun x => g x-a) K := by
  refine ⟨hg.pos,fun x y => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact hg.bound x y

theorem as_test (hg : ValueLip g K) : TestLip (fun _ => g) K :=
  ⟨hg.pos,fun _ _ x y => (hg.bound x y).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hg.pos)⟩

theorem shift (hg : ValueLip g K) (C : Cut d) (D : Arm d) (x : V d) :
    Integrable (fun z => g (x+z)) (C.noise D) := hg.as_test.shift (C.noise_int D) 0 x

theorem comp_int (hg : ValueLip g K) {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {X : Ω → V d} (hm : Measurable X)
    (hi : Integrable (fun ω => ‖X ω‖) ρ) : Integrable (fun ω => g (X ω)) ρ := by
  refine ((hi.const_mul K).add (integrable_const |g 0|)).mono'
    ((hg.cont.measurable.comp hm).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have he := hg.bound (X ω) 0
  rw [sub_zero] at he
  rw [Real.norm_eq_abs]
  change |g (X ω)| ≤ K*‖X ω‖ + |g 0|
  simpa only [sub_add_cancel] using ((abs_add_le (g (X ω)-g 0) (g 0)).trans (add_le_add_left he _))

theorem smooth (hg : ValueLip g K) (C : Cut d) (D : Arm d) :
    ValueLip (C.smooth D g) K := by
  refine ⟨hg.pos,fun x y => ?_⟩
  rw [Cut.smooth,Cut.smooth,← integral_sub (hg.shift C D x) (hg.shift C D y)]
  apply int_bound
  intro z
  simpa only [add_sub_add_right_eq_sub] using hg.bound (x+z) (y+z)

theorem smooth_mono (hg : ValueLip g K) (hf : ValueLip f L) (h : C.Singular D)
    (hD : D.Stochastic) (hx : x ∈ tangent d) (he : ∀ u ∈ tangent d, g u ≤ f u) :
    C.smooth D g x ≤ C.smooth D f x :=
  integral_mono_ae (hg.shift C D x) (hf.shift C D x)
    ((h.centered hD).2.1.mono fun _ hz => he _ ((tangent d).add_mem hx hz))

theorem smooth_shift (hg : ValueLip g K) (hf : ValueLip f L) (h : C.Singular D)
    (hD : D.Stochastic)
    (he : ∀ z ∈ tangent d, g (x+z) ≤ f (y+z) + a) :
    C.smooth D g x ≤ C.smooth D f y + a := by
  have ht := integral_mono_ae (hg.shift C D x) ((hf.shift C D y).add (integrable_const a))
    ((h.centered hD).2.1.mono fun _ hz => he _ hz)
  simp only [Pi.add_apply] at ht
  rwa [integral_add (hf.shift C D y) (integrable_const _),integral_const,probReal_univ,one_smul] at ht

theorem smooth_sub (hg : ValueLip g K) (C : Cut d) (D : Arm d) (a : ℝ) (x : V d) :
    C.smooth D (fun y => g y-a) x = C.smooth D g x-a := by
  unfold Cut.smooth
  rw [integral_sub (hg.shift C D x) (integrable_const _),integral_const,probReal_univ,one_smul]

theorem smooth_error (hg : ValueLip g K) (C : Cut d) (D : Arm d) (x : V d) :
    |C.smooth D g x - g x| ≤ K * ∫ z, ‖z‖ ∂C.noise D := by
  have he : g x = ∫ _ : V d, g x ∂C.noise D := by rw [integral_const,probReal_univ,one_smul]
  rw [Cut.smooth,he,← integral_sub (hg.shift C D x) (integrable_const _),
    ← Real.norm_eq_abs,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hg.shift C D x).sub (integrable_const _)).norm ((C.noise_int D).const_mul _) ?_)
  intro z
  change ‖g (x+z) - g x‖ ≤ K*‖z‖
  rw [Real.norm_eq_abs]
  simpa only [add_sub_cancel_left] using hg.bound (x+z) x

theorem smooth_convex (hg : ValueLip g K) (h : C.Singular D) (hD : D.Stochastic)
    (hc : ConvexOn ℝ (tangent d : Set (V d)) g) :
    ConvexOn ℝ (tangent d : Set (V d)) (C.smooth D g) := by
  refine ⟨hc.1,?_⟩
  intro x hx y hy a b ha hb hab
  unfold Cut.smooth
  simp only [smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((hg.shift C D x).const_mul a) ((hg.shift C D y).const_mul b)]
  refine integral_mono_ae (hg.shift C D _)
    (((hg.shift C D x).const_mul a).add ((hg.shift C D y).const_mul b)) ?_
  filter_upwards [(h.centered hD).2.1] with z hz
  have he := hc.2 ((tangent d).add_mem hx hz) ((tangent d).add_mem hy hz) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at he
  exact he

end ValueLip
end Whittle
