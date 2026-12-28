/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Feedback
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Borel minimum-norm selection on closed graphs with convex fibers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Metric
namespace Decision
variable {d : ℕ}

theorem measurable_projection {s : Set (V d × V d)} (hs : IsClosed s) :
    MeasurableSet (Prod.fst '' s) := by
  have he : Prod.fst '' s = ⋃ n : ℕ,
      Prod.fst '' (s ∩ closedBall (0 : V d × V d) (n:ℝ)) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (dist a 0)
      exact ⟨n,a,⟨ha,hn.le⟩,rfl⟩
    · rintro ⟨n,a,ha,rfl⟩
      exact ⟨a,ha.1,rfl⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (((isCompact_closedBall _ _).inter_left hs).image continuous_fst).measurableSet

def closest (s : Set (V d × V d)) :=
  {p ∈ s | ∀ u, (p.1,u) ∈ s → ‖p.2‖ ≤ ‖u‖}

theorem closest_measurable {s : Set (V d × V d)} (hs : IsClosed s) :
    MeasurableSet (closest s) := by
  let A := fun r : ℚ => Prod.fst '' (s ∩ {p | ‖p.2‖ ≤ (r:ℝ)})
  have ha (r : ℚ) : MeasurableSet (A r) :=
    measurable_projection (hs.inter (isClosed_le continuous_snd.norm continuous_const))
  have he : closest s = s \ ⋃ r : ℚ, Prod.fst ⁻¹' A r ∩ {p | (r:ℝ) < ‖p.2‖} := by
    ext p
    rw [Set.mem_sdiff,Set.mem_iUnion]
    apply and_congr_right
    intro _
    constructor
    · rintro h ⟨r,⟨⟨x,u⟩,⟨hs',hu⟩,hx⟩,hr⟩
      change x = p.1 at hx
      subst x
      exact (not_lt.mpr ((h u hs').trans hu)) hr
    · intro h u hu
      by_contra! ht
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ht
      exact h ⟨r,⟨(p.1,u),⟨hu,hr.le⟩,rfl⟩,hr'⟩
  rw [he]
  exact hs.measurableSet.diff (MeasurableSet.iUnion fun r =>
    (measurable_fst (ha r)).inter (measurableSet_lt measurable_const measurable_snd.norm))

theorem closest_unique {s : Set (V d × V d)} {x u v : V d}
    (hc : Convex ℝ {a | (x,a) ∈ s}) (hu : (x,u) ∈ closest s) (hv : (x,v) ∈ closest s) :
    u = v := by
  have hm := hc hu.1 hv.1 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have hd : ‖u‖ ≤ ‖(1/2:ℝ) • u + (1/2:ℝ) • v‖ := hu.2 _ hm
  rw [← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hd
  have he : ‖u‖ = ‖v‖ := le_antisymm (hu.2 _ hv.1) (hv.2 _ hu.1)
  have hp := parallelogram_law_with_norm ℝ u v
  rw [← he] at hp
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem select_closed {s : Set (V d × V d)} (hs : IsClosed s)
    (hc : ∀ x ∈ tangent d, Convex ℝ {u | (x,u) ∈ s})
    (hn : ∀ x ∈ tangent d, ∃ u, (x,u) ∈ s) :
    ∃ σ : Selector d, Measurable σ ∧ ∀ x ∈ tangent d, (x,σ x) ∈ s := by
  have he (x : tangent d) : ∃ y, (x.val,y) ∈ closest s := by
    have hS : IsClosed {a | (x.val,a) ∈ s} :=
      hs.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨u,hu,h⟩ := hS.exists_infDist_eq_dist (hn _ x.property) 0
    refine ⟨u,hu,?_⟩
    intro v hv
    have ha := infDist_le_dist_of_mem (x := 0) (s := {a | (x.val,a) ∈ s}) (y := v) hv
    rw [h,dist_zero_left,dist_zero_left] at ha
    exact ha
  choose σ hσ using he
  have hm : Measurable σ := by
    intro t ht
    let A := closest s ∩ (Prod.fst ⁻¹' (tangent d : Set (V d))) ∩ (Prod.snd ⁻¹' t)
    have hA : MeasurableSet A := ((closest_measurable hs).inter
      (measurable_fst (tangent d).isClosed_of_finiteDimensional.measurableSet)).inter (measurable_snd ht)
    have hi : Set.InjOn Prod.fst A := by
      rintro ⟨x,u⟩ hu ⟨y,v⟩ hv hxy
      change x = y at hxy
      subst y
      exact Prod.ext rfl (closest_unique (hc x hu.1.2) hu.1.1 hv.1.1)
    have ht' : σ ⁻¹' t = Subtype.val ⁻¹' (Prod.fst '' A) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x.val,σ x),⟨⟨hσ x,x.property⟩,hx⟩,rfl⟩
      · rintro ⟨⟨y,v⟩,hv,hxy⟩
        change y = x.val at hxy
        subst y
        change σ x ∈ t
        rw [closest_unique (hc x x.property) (hσ x) hv.1.1]
        exact hv.2
    rw [ht']
    exact measurable_subtype_coe (hA.image_of_measurable_injOn measurable_fst hi)
  obtain ⟨f,hf,hf'⟩ := (Proofs.extension d).1 σ hm
  exact ⟨f,hf,fun x hx => by rw [hf' ⟨x,hx⟩]; exact (hσ ⟨x,hx⟩).1⟩

end Decision
end Whittle
