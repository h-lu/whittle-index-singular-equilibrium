/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MinimumLimits

/-! # Continuous dependence of the normalized average-cost solution on the quota -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ}
    {x : V d} {z : ℕ → ℝ} {g : V d → ℝ}

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hr : C.Rank D)
include T h hS hs

theorem equation_limit (hz : Tendsto z atTop (𝓝 β))
    (he : ∀ y ∈ tangent d, Tendsto (fun n => C.v D ν (z n) y) atTop (𝓝 (g y))) :
    C.Equation D ν β 1 g (fun x => C.JOpt D ν β + g x) := by
  have H (n : ℕ) := (T.optimal h hS hs (z n)).normal
  intro x hx
  have hf := (((T.opt_lip h hS hs).continuous.tendsto _).comp hz).add (he x hx)
  constructor
  · choose U hu using fun n => (T.optimal h hS hs (z n)).minima hx
    obtain ⟨u,hm,φ,hφ,hu'⟩ := h.minimum_subseq hS hs hz tendsto_const_nhds (fun _ => hx) hu
    have ht := bell_limit h hS.1 (fun n => (H (φ n)).lip)
      (g := g) (fun y hy => (he y hy).comp hφ.tendsto_atTop)
      (tendsto_const_nhds (x := (1:ℝ))) hx ν hu'
    exact ⟨u,hm,tendsto_nhds_unique_of_eventuallyEq ht (hf.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => (mem_minimizers.mp (hu (φ n))).2)⟩
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨U,hu',ht⟩ := h.approx_action hz hu
    exact le_of_tendsto_of_tendsto' hf
      (bell_limit h hS.1 (fun n => (H n).lip) he tendsto_const_nhds hx ν ht)
      (fun n => (H n).equation.le hx (hu' n))

include hr

theorem v_subseq (hz : Tendsto z atTop (𝓝 β)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ y ∈ tangent d, Tendsto (fun n => C.v D ν (z (φ n)) y) atTop (𝓝 (C.v D ν β y)) := by
  have H (n : ℕ) := (T.optimal h hS hs (z n)).normal
  obtain ⟨g,φ,hφ,hg⟩ := ValueLip.compact (fun n => (H n).lip) (fun n => (H n).zero)
  have ht (y) (hy : y ∈ tangent d) :
      Tendsto (fun n => C.v D ν (z (φ n)) y) atTop (𝓝 (tangentExt g y)) := by
    rw [tangentExt_eq hy]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hg (‖y‖+1) (by positivity) ε hε] with n hn
    rw [Real.dist_eq]
    exact hn _ hy (le_add_of_nonneg_right zero_le_one)
  have hl : ValueLip (tangentExt g) T.K := by
    apply ValueLip.extend T.k_nonneg
    intro x hx y hy
    rw [← tangentExt_eq (g := g) hx,← tangentExt_eq (g := g) hy]
    exact le_of_tendsto' (((ht _ hx).sub (ht _ hy)).abs) (fun n => (H (φ n)).lip.bound _ _)
  have hf : C.Factors D (tangentExt g) := fun y hy => tendsto_nhds_unique_of_eventuallyEq
    (ht _ hy) (ht _ (C.proj_tangent D y)) (Eventually.of_forall fun n => (H (φ n)).factor _ hy)
  have h0 : tangentExt g 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (ht _ (tangent d).zero_mem) tendsto_const_nhds (Eventually.of_forall fun n => (H (φ n)).zero)
  have ho := T.equation_limit h hS hs (hz.comp hφ.tendsto_atTop) ht
  have hu := (T.optimal h hS hs β).unique h hS hs hr hl hf h0 ho
  exact ⟨φ,hφ,fun y hy => by rw [← hu hy]; exact ht _ hy⟩

theorem v_pointwise (hz : Tendsto z atTop (𝓝 β)) (hx : x ∈ tangent d) :
    Tendsto (fun n => C.v D ν (z n) x) atTop (𝓝 (C.v D ν β x)) := by
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,_,ht⟩ := T.v_subseq h hS hs hr (hz.comp hψ)
  exact ⟨φ,ht _ hx⟩

theorem v_moving (hz : Tendsto z atTop (𝓝 β)) {X : ℕ → V d}
    (hx : Tendsto X atTop (𝓝 x)) (hy : x ∈ tangent d) :
    Tendsto (fun n => C.v D ν (z n) (X n)) atTop (𝓝 (C.v D ν β x)) :=
  ValueLip.moving (fun n => (T.optimal h hS hs (z n)).normal.lip) hx
    (T.v_pointwise h hS hs hr hz hy)

theorem v_cont : Continuous (fun z : ℝ × V d => C.v D ν z.1 (C.proj D z.2)) := by
  apply continuous_iff_seqContinuous.mpr
  intro X x hx
  exact T.v_moving h hS hs hr hx.fst_nhds (((C.proj D).continuous.tendsto _).comp hx.snd_nhds)
    (C.proj_tangent D _)

end TrackingData
end Cut
end Whittle
