/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ParameterBias

/-! # Joint continuity of cost and projected mean without continuity of selectors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ}
    {x u : V d} {z : ℕ → ℝ} {X U : ℕ → V d}

theorem mean_mem (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (y : V d) :
    C.projectedMean D ν β i y ∈ C.visible D := C.proj_mem D _

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hr : C.Rank D)
include T h hS hs hr

theorem minimum_limit (hz : Tendsto z atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x))
    (hu : Tendsto U atTop (𝓝 u)) (ht : x ∈ tangent d)
    (hm : ∀ i, U i ∈ C.minimizers D ν (z i) (X i)) :
    u ∈ C.minimizers D ν β x := by
  refine ⟨action_limit hz hx hu (fun i => (hm i).1),?_⟩
  have hd := ((C.drift_cont D).tendsto (x,u)).comp (hx.prodMk_nhds hu)
  simp only [Function.comp_def] at hd
  have ha := ValueLip.smooth_limit h hS.1 (fun i => (T.optimal h hS hs (z i)).normal.lip)
    (g := C.v D ν β) (fun y hy => T.v_pointwise h hS hs hr hz hy) (C.drift_mem hS.1 ht u) hd
  have hb := (((T.opt_lip h hS hs).continuous.tendsto _).comp hz).add
    (T.v_moving h hS hs hr hz hx ht)
  have hc := ((((dot_continuous (C.cost D ν)).tendsto _).comp hu).add ha).sub hb
  exact tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds
    (Eventually.of_forall fun i => (hm i).2)

theorem mean_cost_limit (hz : Tendsto z atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x))
    (ht : x ∈ tangent d) (ht' : ∀ n, X n ∈ tangent d) :
    Tendsto (fun n => (firstCost C D ν (z n) (X n),C.projectedMean D ν (z n) .optimum (X n)))
      atTop (𝓝 (firstCost C D ν β x,C.projectedMean D ν β .optimum x)) := by
  choose U hU using fun n => (T.optimal h hS hs (z n)).minima (ht' n)
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨u,_,ψ,hψ,hu⟩ := h.minimum_subseq hS hs (hz.comp hφ) (hx.comp hφ)
    (fun n => ht' _) (fun n => hU (φ n))
  let p := φ ∘ ψ
  have hp := hφ.comp hψ.tendsto_atTop
  have hm := T.minimum_limit h hS hs hr (hz.comp hp) (hx.comp hp) hu ht (fun i => hU _)
  obtain ⟨he,he'⟩ := (T.optimal h hS hs β).common h hS hs hr ht hm
  have hd := ((C.proj D).continuous.comp (C.drift_cont D)).tendsto (x,u)
  refine ⟨ψ,?_⟩
  rw [← he,← he']
  refine ((((dot_continuous (C.cost D ν)).tendsto _).comp hu).prodMk_nhds
    (hd.comp ((hx.comp hp).prodMk_nhds hu))).congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨hf,hf'⟩ := (T.optimal h hS hs _).common h hS hs hr (ht' (p n)) (hU (p n))
  exact Prod.ext hf hf'

theorem mean_cost_cont :
    Continuous (fun z : ℝ × V d => (firstCost C D ν z.1 (C.proj D z.2),
      C.projectedMean D ν z.1 .optimum (C.proj D z.2))) := by
  apply continuous_iff_seqContinuous.mpr
  intro X x hx
  exact T.mean_cost_limit h hS hs hr hx.fst_nhds
    (((C.proj D).continuous.tendsto _).comp hx.snd_nhds)
    (C.proj_tangent D _) (fun _ => C.proj_tangent D _)

end TrackingData
end Cut
end Whittle
