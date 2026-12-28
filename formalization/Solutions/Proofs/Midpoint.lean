/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MidpointCell
public import Mathlib.Algebra.Order.Interval.Set.Group

/-! # Summing the midpoint rule on every translate of a lattice -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Set
namespace Midpoint

theorem variations {g : ℝ → ℝ} (hg : BoundedVariationOn g univ)
    (s : ℤ → Set ℝ) (hs : ∀ i j : ℤ, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x ≤ y) (u : Finset ℤ) :
    ∑ i ∈ u, (eVariationOn g (s i)).toReal ≤ (eVariationOn g (⋃ i ∈ u, s i)).toReal := by
  induction u using Finset.induction_on_max with
  | empty => simp
  | insert n u h ih =>
    have hn : n ∉ u := fun h' => (h n h').false
    let S := ⋃ i ∈ u, s i
    have he : (⋃ i ∈ insert n u, s i) = S ∪ s n := by
      ext x
      simp [S,or_comm]
    have hv : eVariationOn g S + eVariationOn g (s n) ≤ eVariationOn g (S ∪ s n) := by
      refine eVariationOn.add_le_union g ?_
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact hs i n (h i hi) x hx
    rw [he, Finset.sum_insert hn,add_comm]
    refine (add_le_add_left ih _).trans ?_
    rw [← ENNReal.toReal_add (hg.mono (subset_univ S)) (hg.mono (subset_univ (s n)))]
    exact ENNReal.toReal_mono (hg.mono (subset_univ _)) hv

theorem partition {f : ℝ → ℝ} (hi : Integrable f) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    HasSum (fun j : ℤ => ∫ x in Ioc (a + t*j - t/2) (a + t*j + t/2), f x) (∫ x, f x) := by
  let s := fun j : ℤ => Ioc (a-t/2 + j • t) (a-t/2 + (j+1) • t)
  have hs : (⋃ i, s i) = univ := iUnion_Ioc_add_zsmul ht _
  have h := hasSum_integral_iUnion (μ := volume) (f := f) (s := s)
    (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul _ _)
    (by rw [hs]; exact hi.integrableOn)
  rw [hs,setIntegral_univ] at h
  convert h using 1
  funext i
  dsimp [s]
  rw [zsmul_eq_mul,zsmul_eq_mul,Int.cast_add,Int.cast_one]
  congr 3 <;> ring

end Midpoint

theorem Proofs.midpoint : Support.Lattice.MidpointGoal := by
  refine ⟨1,one_pos,?_⟩
  intro f g hf hi hd hg a t ht
  let v := fun j : ℤ => f (a+t*j)
  let s := fun j : ℤ => Icc (a+t*j-t/2) (a+t*j+t/2)
  let G := fun j : ℤ => ∫ x in Ioc (a+t*j-t/2) (a+t*j+t/2), f x
  let E := fun j : ℤ => t*v j - G j
  have hs : ∀ i j : ℤ, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x ≤ y := by
    intro i j hij x hx y hy
    have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact hx.2.trans (le_trans (by linarith [mul_le_mul_of_nonneg_left hij' ht.le] :
      a+t*i+t/2 ≤ a+t*j-t/2) hy.1)
  have hm (u : Finset ℤ) : ∑ j ∈ u, ‖E j‖ ≤ t^2 * (eVariationOn g univ).toReal := by
    calc
      _ ≤ ∑ j ∈ u, t^2 * (eVariationOn g (s j)).toReal :=
        Finset.sum_le_sum fun j _ => Midpoint.cell hf hi hd hg ht _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((Midpoint.variations hg s hs u).trans
          (ENNReal.toReal_mono hg (eVariationOn.mono _ (subset_univ _)))) (sq_nonneg _)
  have hp : 0 ≤ fun j => ‖E j‖ := fun j => norm_nonneg _
  have he := summable_of_sum_le hp hm
  have hG : HasSum G (∫ x, f x) := Midpoint.partition hi ht a
  have htv : Summable (fun j => t*v j) :=
    (he.of_norm.add hG.summable).congr fun j => sub_add_cancel _ _
  have hv : Summable v := (htv.mul_left t⁻¹).congr fun j => inv_mul_cancel_left₀ ht.ne' _
  refine ⟨hv,?_⟩
  have h := (norm_tsum_le_tsum_norm he).trans (Real.tsum_le_of_sum_le hp hm)
  dsimp only [E] at h
  rw [htv.tsum_sub hG.summable,tsum_mul_left,hG.tsum_eq,Real.norm_eq_abs] at h
  rw [one_mul]
  exact h

end Whittle
