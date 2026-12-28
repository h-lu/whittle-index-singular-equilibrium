/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalFiber

/-! # Hausdorff continuity of the minimizing polytope -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support EqualitySystem Metric
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ}
    {x : V d} {z : ℕ → ℝ} {X : ℕ → V d}

theorem TrackingData.rhs_cont (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hr : C.Rank D) :
    Continuous (fun z : ℝ × V d => C.optimalRhs D ν z.1 z.2) := by
  have hc := T.mean_cost_cont h hS hs hr
  exact (continuous_fst.sub ((dot_continuous _).comp continuous_snd)).prodMk
    ((hc.snd.sub ((C.proj D).continuous.comp
      ((C.A D).continuous_of_finiteDimensional.comp continuous_snd))).prodMk hc.fst)

theorem TrackingData.face_limit (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hr : C.Rank D)
    (hx : x ∈ C.visible D) (hz : Tendsto z atTop (𝓝 β))
    (ht : ∀ n, X n ∈ C.visible D) (hy : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => hausdorffDist (C.minimizers D ν (z n) (X n)) (C.minimizers D ν β x))
      atTop (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := stability (C.optimalMatrix D ν)
  have hc := ((T.rhs_cont h hS hs hr).tendsto (β,x)).comp (hz.prodMk_nhds hy)
  have he := ((hc.sub_const (C.optimalRhs D ν β x)).norm.const_mul M)
  simp only [Function.comp_def,sub_self,norm_zero,mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => hausdorffDist_nonneg) (fun n => ?_)
  have hu {a : V d} (ha : a ∈ C.visible D) (γ : ℝ) :
      C.minimizers D ν γ a = fiber (C.optimalMatrix D ν) (C.optimalRhs D ν γ a) := by
    simpa only [proj_self ha] using (T.optimal h hS hs γ).fiber_eq h hS hs hr (visible_mem ha)
  rw [hu hx,hu (ht n)]
  exact hm _ _ (by rw [← hu (ht n)]; exact (T.optimal h hS hs _).minima (visible_mem (ht n)))
    (by rw [← hu hx]; exact (T.optimal h hS hs _).minima (visible_mem hx))

end Cut

theorem Proofs.face : FaceGoal := by
  intro d D C ν hS h hs hr β x hx
  obtain ⟨T⟩ := h.trackingData hS ν
  have H := T.optimal h hS hs β
  obtain ⟨hc,hv⟩ := H.compact_fiber h hS hs hr hx
  refine ⟨H.minima (C.proj_tangent D x),hc,hv,?_,fun z w hz hw hw' =>
    T.face_limit h hS hs hr (C.proj_mem D x) hz hw hw'⟩
  exact Set.ext fun _ => H.minimum_iff h hS hs hr hx

end Whittle
