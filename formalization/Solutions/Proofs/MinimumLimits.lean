/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.UniqueBias
public import Solutions.Proofs.StationaryContinuity

/-! # Limit actions when both the quota parameter and the state vary -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Metric
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ}
    {x u : V d} {z : ℕ → ℝ} {X U : ℕ → V d}

theorem action_limit (hz : Tendsto z atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x))
    (hu : Tendsto U atTop (𝓝 u)) (hm : ∀ i, U i ∈ C.actions (z i) (X i)) :
    u ∈ C.actions β x := by
  refine ⟨fun j => ge_of_tendsto' (((coord_continuous j).tendsto _).comp hu)
    (fun n => (hm n).1 j),?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (((dot_continuous C.s).tendsto _).comp hu)
    (hz.sub (((dot_continuous C.H).tendsto _).comp hx)) (Eventually.of_forall fun n => (hm n).2)

theorem Singular.approx_action (h : C.Singular D) (hz : Tendsto z atTop (𝓝 β))
    (hu : u ∈ C.actions β x) :
    ∃ U : ℕ → V d, (∀ i, U i ∈ C.actions (z i) x) ∧ Tendsto U atTop (𝓝 u) := by
  refine ⟨fun i => u+C.w (z i-β) 0,fun i => ?_,?_⟩
  · have hw := h.w_mem (z i-β) 0
    refine ⟨fun j => add_nonneg (hu.1 j) (hw.1 j),?_⟩
    rw [dot_add,hu.2,hw.2]
    simp only [dot,PiLp.zero_apply,mul_zero,Finset.sum_const_zero]
    ring
  have ht : Tendsto (fun i => z i-β) atTop (𝓝 0) := by
    simpa using hz.sub_const β
  simpa [Function.comp_def] using (((C.w_cont.tendsto (0,0)).comp
    (ht.prodMk_nhds (tendsto_const_nhds (x := (0:V d))))).const_add u)

theorem Singular.minimum_bound (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β, |β| ≤ R → ∀ x ∈ tangent d,
      ∀ u ∈ C.minimizers D ν β x, ‖u‖ ≤ M*(1+‖x‖) := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨_,_,M,_,_,hM,_,_,hd⟩ := T.drift h hS hs hR
  refine ⟨M,hM,?_⟩
  intro β hb x hx u hu
  have he := (mem_minimizers.mp hu).2
  have ht := (hd β hb).step _ hx u hu.1 0 le_rfl (by rw [he,add_zero])
  exact (norm_le_l1 _).trans (by simpa only [add_zero,l1] using ht.2)

theorem Singular.minimum_subseq (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hz : Tendsto z atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x))
    (ht : ∀ i, X i ∈ tangent d) (hm : ∀ i, U i ∈ C.minimizers D ν (z i) (X i)) :
    ∃ u ∈ C.actions β x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (U ∘ φ) atTop (𝓝 u) := by
  obtain ⟨R,hR,_,hb⟩ := bound_sequence hz
  obtain ⟨A,hA⟩ := hx.norm.bddAbove_range
  obtain ⟨M,hM,hb'⟩ := h.minimum_bound hS hs hR
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_closedBall (0 : V d) (M*(1+A))).tendsto_subseq
    (x := U) (fun i => by
      rw [mem_closedBall,dist_zero_right]
      exact (hb' _ (hb i) _ (ht i) _ (hm i)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (hA (Set.mem_range_self i)) _) hM.le))
  exact ⟨u,action_limit (hz.comp hφ.tendsto_atTop) (hx.comp hφ.tendsto_atTop)
    hu (fun n => (hm (φ n)).1),φ,hφ,hu⟩

end Cut
end Whittle
