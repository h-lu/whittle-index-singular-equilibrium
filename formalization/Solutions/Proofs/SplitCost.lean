/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitScale

/-! # A simultaneous family of categorical couplings with common Gaussian source -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Fourier
open Quantile Support
variable {d : ℕ} {p q : V d} {a : unitInterval} {i : State d} {n : ℕ} {k : ℝ → ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → Ω → V d} {G : Ω → V d} {M : ℝ}

structure Samples (p : V d) (μ : Measure Ω) (F : ℕ → Ω → V d) (G : Ω → V d) (M : ℝ) : Prop where
  count : ∀ n, Measurable (F n)
  normal : Measurable G
  finite : ∀ n, μ.map (F n) = categoryLaw p n
  gaussian : μ.map G = multivariateGaussian 0 (catCov p)
  error : ∀ n, SqBound μ (fun ω => F n ω - Real.sqrt n • G ω) M

theorem Samples.step_cost (h : Samples q μ F G M) (hk : Ordered n a k) (v : V d)
    (hr : SqBound Quantile.normal (fun t => X n a k t - scale n a*t) (9/4)) :
    SqBound (Quantile.normal.prod μ)
      (fun z => split n a k v F z - Real.sqrt n • gaussPart a v G z)
      (2*(9/4 * ‖v‖^2 + 2*(M + 1*(∫ y, ‖G y‖^2 ∂μ)))) := by
  let R := fun t => X n a k t - scale n a*t
  let A := fun z : ℝ × Ω => R z.1 • v
  let B := fun z : ℝ × Ω => F (n-k z.1) z.2 - Real.sqrt (n-k z.1 : ℕ) • G z.2
  let H := fun z : ℝ × Ω => delta n a k z.1 • G z.2
  have ha : SqBound (Quantile.normal.prod μ) A (9/4 * ‖v‖^2) :=
    hr.outer (G := fun _ : Ω => v) ⟨integrable_const _,by simp⟩
  have ht : Measurable (fun z : ℝ × Ω => k z.1) := hk.mono.measurable.comp measurable_fst
  have hb : Measurable B := by
    unfold B
    exact (measurable_select ht (F := fun j z => F (n-j) z.2)
      (fun j => (h.count _).comp measurable_snd)).sub
        (((Measurable.of_discrete (f := fun j => Real.sqrt (n-j : ℕ))).comp ht).smul
          (h.normal.comp measurable_snd))
  have hh : Measurable H :=
    ((Measurable.of_discrete (f := fun j => Real.sqrt (n-j : ℕ) -
      Real.sqrt n * Real.sqrt (1-(a : ℝ)))).comp ht).smul (h.normal.comp measurable_snd)
  have hb' : SqBound (Quantile.normal.prod μ) B M :=
    SqBound.fiber hb.aestronglyMeasurable fun t => h.error (n-k t)
  have hg : SqBound μ G (∫ y, ‖G y‖^2 ∂μ) := ⟨gauss_second h.normal h.gaussian,le_rfl⟩
  have hh' := (delta_bound hk).outer hg
  have he : (fun z => split n a k v F z - Real.sqrt n • gaussPart a v G z) =
      (fun z => A z + (B z + H z)) := by
    funext z
    unfold A B H R delta X split gaussPart
    rw [scale_factor]
    module
  have hs := (split_meas a n hk.mono.measurable v h.count).sub
    ((measurable_const (a := Real.sqrt n)).smul (gaussPart_meas a v h.normal))
  rw [he]
  refine ha.add (hb'.add hh' (hb.add hh).aestronglyMeasurable) ?_
  rw [← he]
  exact hs.aestronglyMeasurable

def Represent (p : V d) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (F : ℕ → Ω → V d) (G : Ω → V d) (M : ℝ), Samples p μ F G M

theorem Represent.mix (hq : simplex q) (hp : simplex p) (ha : 0 < (a : ℝ))
    (hb : (a : ℝ) < 1) (he : p = (a : ℝ) • e i + (1-(a : ℝ)) • q) (h : Represent q) :
    Represent p := by
  obtain ⟨Ω,m,μ,hμ,F,G,L,w⟩ := h
  choose k hk hi ht using fun n => ordered_count n a ha hb
  let v := e i - q
  refine ⟨ℝ × Ω,inferInstance,normal.prod μ,inferInstance,
    fun n => split n a (k n) v F,gaussPart a v G,2*(9/4*‖v‖^2 + 2*(L+1*(∫ y, ‖G y‖^2 ∂μ))),
    fun n => split_meas a n (hk n).mono.measurable v w.count,
    gaussPart_meas a v w.normal,fun n => split_law hp hq he (hk n) w.count w.finite,
    gaussPart_law hp hq he w.normal w.gaussian,
    fun n => w.step_cost (hk n) v (SqBound.real (hi n) (ht n))⟩

end Fourier
end Whittle
