/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridWeight

/-! # Absolute weighted sums on a translated lattice -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice.Grid
variable {k : ℕ} {a : V k} {t F G A : ℝ} {f g : V k → ℝ}

def SumAt (a : V k) (t : ℝ) (f : V k → ℝ) (F : ℝ) :=
  HasSum (fun n => t^k * f (node a t n)) F

namespace SumAt

theorem congr (hf : SumAt a t f F) (he : ∀ z, f z = g z) : SumAt a t g F := by
  rwa [← funext he]

theorem add (hf : SumAt a t f F) (hg : SumAt a t g G) :
    SumAt a t (fun z => f z + g z) (F + G) := by
  simp only [SumAt,mul_add]
  exact HasSum.add hf hg

theorem sub (hf : SumAt a t f F) (hg : SumAt a t g G) :
    SumAt a t (fun z => f z - g z) (F - G) := by
  simp only [SumAt,mul_sub]
  exact HasSum.sub hf hg

theorem mul (hf : SumAt a t f F) (c : ℝ) :
    SumAt a t (fun z => c * f z) (c * F) := by
  simp only [SumAt,mul_left_comm (t^k) c]
  exact HasSum.mul_left c hf

theorem sum {ι : Type*} [Fintype ι] {u : ι → V k → ℝ} {U : ι → ℝ}
    (hf : ∀ i, SumAt a t (u i) (U i)) :
    SumAt a t (fun z => ∑ i, u i z) (∑ i, U i) := by
  simp only [SumAt,mul_sum]
  exact hasSum_sum (f := fun i n => t^k * u i (node a t n)) fun i _ => hf i

theorem move (hf : SumAt a t f F) (m : Index k) :
    SumAt a t (fun z => f (z-t • integerVec m)) F := by
  have he := (Equiv.subRight m).hasSum_iff.mpr (show HasSum _ F from hf)
  have hh (n : Index k) : node a t (n-m) = node a t n - t • integerVec m := by
    rw [eq_sub_iff_add_eq,← node_add,sub_add_cancel]
  simpa only [SumAt,Function.comp_def,Equiv.subRight_apply,hh] using he

theorem le (hf : SumAt a t f F) (hg : SumAt a t g G) (ht : 0 < t)
    (he : ∀ z, f z ≤ g z) : F ≤ G :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_left (he (node a t n)) (pow_nonneg ht.le k)) hf hg

theorem abs_bound (hf : SumAt a t f F) (hg : SumAt a t g G) (ht : 0 < t)
    (he : ∀ n, |f (node a t n)| ≤ g (node a t n)) : |F| ≤ G := by
  rw [← Real.norm_eq_abs,← (show HasSum _ F from hf).tsum_eq]
  refine (norm_tsum_le_tsum_norm (HasSum.summable hf).norm).trans
    (hasSum_le ?_ (HasSum.summable hf).norm.hasSum hg)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht _)]
  exact mul_le_mul_of_nonneg_left (he n) (by positivity)

theorem dominated (hg : SumAt a t g G) (ht : 0 < t)
    (he : ∀ z, |f z| ≤ g z) : ∃ F, SumAt a t f F ∧ |F| ≤ G := by
  have hh : Summable (fun n => t^k * f (node a t n)) := by
    refine (HasSum.summable hg).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht _)]
    exact mul_le_mul_of_nonneg_left (he _) (by positivity)
  exact ⟨_,hh.hasSum,abs_bound hh.hasSum hg ht fun _ => he _⟩

end SumAt

theorem wt_sum (a : V k) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ W, SumAt a t wt W ∧ W ≤ integralBound k := by
  have hi := (tile_sum (wt_int k) ht a).mul_left ((1+(k:ℝ))^(k+1))
  have hl n := wt_tile ht hu (node a t n)
  have hw := hi.summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg ht.le _)
    (wt_pos _).le) hl
  exact ⟨_,hw.hasSum,(hasSum_le hl hw.hasSum hi).trans (le_add_of_nonneg_left zero_le_one)⟩

end Support.Lattice.Grid
end Whittle
