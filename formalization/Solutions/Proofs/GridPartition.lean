/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridCells

/-! # Two reflected midpoint decompositions of Lebesgue integration -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Set
namespace Support.Lattice.Grid
variable {k : ℕ} {a z x : V k} {t : ℝ} {f : V k → ℝ}

def slab (b t : ℝ) (j : ℤ) := Ioc (b-t/2 + j • t) (b-t/2 + (j+1) • t)

theorem cell_iff (n : Index k) :
    x ∈ cell (node a t n) t ↔ ∀ i, x i ∈ slab (a i) t (n i) := by
  rw [cell_mem]
  refine forall_congr' fun i => ?_
  rw [node_apply,slab,mem_Ioc,zsmul_eq_mul,zsmul_eq_mul,Int.cast_add,Int.cast_one]
  constructor <;> intro h <;> constructor <;> linarith

theorem cell_union (a : V k) (ht : 0 < t) :
    (⋃ n, cell (node a t n) t) = univ := by
  apply eq_univ_of_forall
  intro x
  have he (i) : ∃ n, x i ∈ slab (a i) t n :=
    mem_iUnion.mp ((iUnion_Ioc_add_zsmul ht (a i-t/2)).symm ▸ mem_univ (x i))
  choose n hn using he
  exact mem_iUnion.mpr ⟨n,(cell_iff _).mpr hn⟩

theorem cell_disjoint (a : V k) (t : ℝ) :
    Pairwise (Function.onFun Disjoint fun n => cell (node a t n) t) := by
  intro n m hnm
  refine disjoint_left.mpr fun x hx hy => hnm (funext fun i => ?_)
  by_contra hi
  exact disjoint_left.mp (pairwise_disjoint_Ioc_add_zsmul (a i-t/2) t hi)
    (cell_iff n |>.mp hx i) (cell_iff m |>.mp hy i)

def tile (t : ℝ) (f : V k → ℝ) (z : V k) := ∫ w in cell 0 t, f (z+w)

theorem tile_eq (t : ℝ) (f : V k → ℝ) (z : V k) :
    tile t f z = ∫ x in cell z t, f x := by
  rw [tile,← integral_indicator (cell_meas _ _),← integral_indicator (cell_meas _ _),
    ← integral_add_left_eq_self ((cell z t).indicator f) z]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ cell 0 t <;> simp [cell_shift,hw]

theorem tile_sum (hf : Integrable f) (ht : 0 < t) (a : V k) :
    HasSum (fun n => tile t f (node a t n)) (∫ x, f x) := by
  have hh := hasSum_integral_iUnion (f := f) (μ := volume)
    (fun n => cell_meas (node a t n) t) (cell_disjoint a t) hf.integrableOn
  rw [cell_union a ht,setIntegral_univ] at hh
  simpa only [tile_eq] using hh

theorem reflected_sum (hf : Integrable f) (ht : 0 < t) (a : V k) :
    HasSum (fun n => ∫ w in cell 0 t, f (node a t n-w)) (∫ x, f x) := by
  have hh := (Equiv.neg (Index k)).hasSum_iff.mpr (tile_sum hf.comp_neg ht (-a))
  simpa only [Function.comp_def,Equiv.neg_apply,node_neg,tile,neg_add,neg_neg,
    ← sub_eq_add_neg,integral_neg_eq_self] using hh

end Support.Lattice.Grid
end Whittle
