/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Projected
public import Solutions.Proofs.Vectors
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # Uniform metric error bound for nonnegative equality systems -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

namespace EqualitySystem
variable {d k : ℕ} (L : V d →ₗ[ℝ] V k)

theorem closed (b : V k) : IsClosed (polytope L b) := by
  simp only [polytope,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (coord_continuous i)).inter
    (isClosed_eq L.continuous_of_finiteDimensional continuous_const)

theorem convex (b : V k) : Convex ℝ (polytope L b) := by
  intro x hx y hy a c ha hc h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i)), ?_⟩
  rw [map_add,map_smul,map_smul,hx.2,hy.2,← add_smul,h,one_smul]

/-- Unit displacement from a nearest feasible point whose zero coordinates are s. -/
def directions (s : Finset (State d)) : Set (V d) :=
  Metric.sphere 0 1 ∩ {v | (∀ i ∈ s, 0 ≤ v i) ∧
    ∀ z : V d, L z = 0 → (∀ i ∈ s, 0 ≤ z i) → ⟪v,z⟫ ≤ 0}

theorem compact (s : Finset (State d)) : IsCompact (directions L s) := by
  apply (isCompact_sphere _ _).inter_right
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (coord_continuous i)).inter ?_
  exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem separation : ∃ c : ℝ, 0 < c ∧ ∀ s, ∀ v ∈ directions L s, c ≤ ‖L v‖ := by
  let S := ⋃ s, directions L s
  have hS : IsCompact S := isCompact_iUnion (compact L)
  by_cases he : S.Nonempty
  · obtain ⟨v,hv,hm⟩ := hS.exists_isMinOn he L.continuous_of_finiteDimensional.norm.continuousOn
    refine ⟨‖L v‖,norm_pos_iff.mpr ?_, fun s w hw => hm (Set.mem_iUnion.mpr ⟨s,hw⟩)⟩
    intro h
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hv
    have hn : ‖v‖ = 1 := by simpa using hs.1
    have hp := hs.2.2 v h hs.2.1
    norm_num [hn] at hp
  exact ⟨1, one_pos, fun s v hv => (he ⟨v,Set.mem_iUnion.mpr ⟨s,hv⟩⟩).elim⟩

theorem small_step {b : V k} {u z : V d} (hu : u ∈ polytope L b)
    (hL : L z = 0) (hz : ∀ i, u i = 0 → 0 ≤ z i) :
    ∃ a : ℝ, 0 < a ∧ u + a • z ∈ polytope L b := by
  have hp (i) : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 ≤ (u+a • z) i := by
    rcases (hu.1 i).eq_or_lt with he|he
    · exact (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).mono fun a ha =>
        add_nonneg (hu.1 i) (mul_nonneg (le_of_lt ha) (hz i he.symm))
    have ht : Tendsto (fun a : ℝ => (u+a • z) i) (𝓝 0) (𝓝 (u i)) := by
      simpa [Function.comp_def] using ((coord_continuous i).comp (show Continuous (fun a : ℝ => u+a • z)
        from by fun_prop)).tendsto 0
    exact ((ht.eventually (lt_mem_nhds he)).mono fun _ h => le_of_lt h).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a,ha,ha'⟩ := ((eventually_all.mpr hp).and self_mem_nhdsWithin).exists
  exact ⟨a,ha',ha,by rw [map_add,map_smul,hL,smul_zero,add_zero,hu.2]⟩

end EqualitySystem
open EqualitySystem

theorem Proofs.hoffman : HoffmanGoal := by
  classical
  intro d k L
  obtain ⟨c,hc,hl⟩ := separation L
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro b he w hw
  obtain ⟨u,hu,hn⟩ := exists_norm_eq_iInf_of_complete_convex he
    (closed L b).isComplete (convex L b) w
  have hh := (norm_eq_iInf_iff_real_inner_le_zero (convex L b) hu).mp hn
  apply (Metric.infDist_le_dist_of_mem hu).trans
  rw [dist_eq_norm,le_inv_mul_iff₀ hc]
  by_cases h : w-u = 0
  · simp [h]
  let s := Finset.univ.filter fun i => u i = 0
  have hd : ‖w-u‖⁻¹ • (w-u) ∈ directions L s := by
    refine ⟨?_,?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    · intro i hi
      apply mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      exact sub_nonneg.mpr ((Finset.mem_filter.mp hi).2.trans_le (hw i))
    intro z hL hz
    obtain ⟨a,ha,hs⟩ := small_step L hu hL (fun i hi =>
      hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    have hp := hh _ hs
    rw [add_sub_cancel_left,inner_smul_right] at hp
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (nonpos_of_mul_nonpos_right hp ha)
  have hp := hl s _ hd
  rw [map_smul,map_sub,hu.2,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    le_inv_mul_iff₀ (norm_pos_iff.mpr h),mul_comm] at hp
  exact hp

end Whittle
