/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BiasBounds
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Compactness of anchored Lipschitz families and the selected discount limit -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Metric Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {K ν β : ℝ}

theorem anchored_compact (d : ℕ) (K : NNReal) :
    IsCompact {g : C(V d,ℝ) | LipschitzWith K g ∧ g 0 = 0} := by
  let S := {g : C(V d,ℝ) | LipschitzWith K g ∧ g 0 = 0}
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have he : ContinuousMap.toFun '' S =
        {f : V d → ℝ | LipschitzWith K f} ∩ {f | f 0 = 0} := by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro hf
        exact ⟨⟨f,hf.1.continuous⟩,hf,rfl⟩
    have hc : IsCompact (Set.univ.pi (fun x : V d =>
        Set.Icc (-((K:ℝ)*‖x‖)) ((K:ℝ)*‖x‖))) := isCompact_univ_pi fun _ => isCompact_Icc
    rw [he]
    refine hc.of_isClosed_subset ((isClosed_setOfPred_lipschitzWith K).inter
      (isClosed_eq (continuous_apply 0) continuous_const)) ?_
    intro f hf x _
    have hb := lipschitzWith_iff_norm_sub_le.mp hf.1 x 0
    rw [hf.2,sub_zero,sub_zero,Real.norm_eq_abs] at hb
    exact abs_le.mp hb
  · exact (LipschitzWith.uniformEquicontinuous (fun f : S => ⇑f.val)
      K (fun f => f.property.1)).equicontinuous

theorem ValueLip.compact {F : ℕ → V d → ℝ} (hf : ∀ n, ValueLip (F n) K)
    (hz : ∀ n, F n 0 = 0) :
    ∃ g : V d → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ x ∈ tangent d, ‖x‖ ≤ R → |F (φ n) x - g x| < ε := by
  let f := fun n => (⟨F n,(hf n).cont⟩ : C(V d,ℝ))
  obtain ⟨g,_,φ,hφ,he⟩ := (anchored_compact d ⟨K,(hf 0).pos⟩).tendsto_subseq
    (x := f) (fun n => ⟨(hf n).lip,hz n⟩)
  refine ⟨g,φ,hφ,?_⟩
  intro R _ ε hε
  have ht := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp he _
    (isCompact_closedBall (0 : V d) R)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
  intro x _ hx
  have hb := hn x (by rw [mem_closedBall,dist_zero_right]; exact hx)
  rw [dist_comm,Real.dist_eq] at hb
  exact hb

namespace Cut
variable {t : ℕ → ℝ} {g : V d → ℝ}

theorem TrackingData.compact (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (β : ℝ)
    (ht : ∀ n, t n ∈ Set.Ioo (0:ℝ) 1) (he : Tendsto t atTop (𝓝 1)) :
    ∃ g, ∃ φ : ℕ → ℕ, StrictMono φ ∧ C.DiscountLimit D ν β g ∧
      ∀ x ∈ tangent d, Tendsto (fun n => C.discountBias D ν β (t (φ n)) x) atTop (𝓝 (g x)) := by
  have H (n : ℕ) := T.normalized h hS hs (ht n) β
  obtain ⟨g,φ,hφ,hg⟩ := ValueLip.compact (fun n => (H n).lip) (fun n => (H n).zero)
  refine ⟨g,φ,hφ,⟨t ∘ φ,fun n => ht _,he.comp hφ.tendsto_atTop,?_⟩,?_⟩
  · intro R hR ε hε
    filter_upwards [hg R hR ε hε] with n hn
    intro x hx hle
    rw [Function.comp_apply,← T.bias_relative h hS hs (ht _) β hx]
    exact hn x hx hle
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hg (‖x‖+1) (by positivity) ε hε] with n hn
    rw [Real.dist_eq]
    exact hn x hx (by linarith)

theorem TrackingData.v_limit (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (β : ℝ) :
    C.DiscountLimit D ν β (C.v D ν β) := by
  have hf : ∃ᶠ θ in 𝓝[<] (1:ℝ), θ ∈ Set.Ioo (0:ℝ) 1 := Eventually.frequently (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨t,he,ht⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨g,_,_,hg,_⟩ := T.compact h hS hs β ht (he.mono_right nhdsWithin_le_nhds)
  obtain ⟨s,hs',ht',hn⟩ := Classical.epsilon_spec (show ∃ g, C.DiscountLimit D ν β g from ⟨g,hg⟩)
  refine ⟨s,hs',ht',?_⟩
  intro R hR ε hε
  filter_upwards [hn R hR ε hε] with n hn'
  intro x hx he'
  rw [v,Submodule.starProjection_eq_self_iff.mpr hx]
  exact hn' x hx he'

theorem TrackingData.bias_limit (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hl : C.DiscountLimit D ν β g) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Set.Ioo (0:ℝ) 1) ∧ Tendsto t atTop (𝓝 1) ∧
      ∀ x ∈ tangent d, Tendsto (fun n => C.discountBias D ν β (t n) x) atTop (𝓝 (g x)) := by
  obtain ⟨t,ht,he,hg⟩ := hl
  refine ⟨t,ht,he,?_⟩
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg (‖x‖+1) (by positivity) ε hε] with n hn
  rw [Real.dist_eq,T.bias_relative h hS hs (ht n) β hx]
  exact hn x hx (by linarith)

end Cut
end Whittle
