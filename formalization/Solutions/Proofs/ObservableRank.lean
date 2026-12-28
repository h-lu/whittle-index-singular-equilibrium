/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CovarianceAlgebra

/-! # Rank after projection onto the observable space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ}

theorem projection_range_iff (K : Submodule ℝ (V d)) {S : Mat d} (hs : S.PosSemidef) :
    (∀ y ∈ K, ∃ z, K.starProjection (linear S z) = y) ↔
    (∀ x ∈ K, x ≠ 0 → 0 < dot x (linear S x)) := by
  have hd (x) (hx : x ∈ K) (z) : dot x (K.starProjection z) = dot x z := by
    rw [dot_inner,dot_inner,← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hx]
  constructor
  · intro h x hx hn
    obtain ⟨z,hz⟩ := h x hx
    apply (psd_quad hs x).lt_of_ne
    intro he
    have ht := hd x hx (linear S z)
    rw [hz,← psd_symm hs,(psd_ker hs).mp he.symm,dot_inner,real_inner_self_eq_norm_sq,
      dot_inner,inner_zero_left] at ht
    exact (pow_pos (norm_pos_iff.mpr hn) 2).ne' ht
  intro h
  let L : K →ₗ[ℝ] K := LinearMap.codRestrict K
    (K.starProjection.toLinearMap.comp ((linear S).comp K.subtype))
    (fun _ => K.starProjection_apply_mem _)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    change (x : V d) = 0
    by_contra hn
    have hp : K.starProjection (linear S x) = 0 := congrArg Subtype.val hx
    have ht := hd _ x.property (linear S x)
    rw [hp,dot_inner,inner_zero_right] at ht
    exact (h _ x.property hn).ne ht
  intro y hy
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hL ⟨y,hy⟩
  exact ⟨z,congrArg Subtype.val hz⟩

namespace Cut
variable {C : Cut d} {D : Arm d}

theorem Singular.cov_psd (h : C.Singular D) (hD : D.Stochastic) : (C.cov D).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (hD.2 _ _).cat_psd.smul (h.1.simplex.1 i)

theorem cov_mem (C : Cut d) (hD : D.Stochastic) (x : V d) :
    linear (C.cov D) x ∈ tangent d := by
  rw [cov,linear_sum]
  simp only [linear_smul]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (cat_mem (hD.2 _ _) x))

theorem Singular.rank_iff (h : C.Singular D) (hD : D.Stochastic) :
    C.Rank D ↔ ∀ x ∈ C.visible D, x ≠ 0 → 0 < dot x (linear (C.cov D) x) :=
  projection_range_iff _ (h.cov_psd hD)

theorem Singular.rank_positive (h : C.Singular D) (hS : D.Standard)
    (hp : ∀ a i j, 0 < D.P a i j) : C.Rank D := by
  rw [h.rank_iff hS.1]
  intro x hx hn
  rw [cov,linear_sum,dot_sum]
  have ht (i) : 0 < dot x (linear (C.p i • catCov (D.row i (C.high i))) x) := by
    rw [linear_smul,dot_smul]
    exact mul_pos (h.1.pos hS.1 hS.2.1 i) (cat_positive (hS.1.2 i _) (hp _ i) hx.1 hn)
  exact sum_pos (fun i _ => ht i) ⟨C.j,mem_univ _⟩

end Cut

theorem Proofs.quotient : QuotientGoal := by
  intro d D C hS h
  exact ⟨mem_tangent,C.mem_invisible D,fun _ hz => Cut.invisible_A hS.1 hz,
    fun x hx => ⟨C.proj_mem D x,C.sub_proj D hx,fun β =>
      ⟨C.actions_proj D hx β,C.w_proj D hx β,C.proj_drift hS.1 hx⟩⟩,
    h.rank_iff hS.1,h.rank_positive hS⟩

end Whittle
