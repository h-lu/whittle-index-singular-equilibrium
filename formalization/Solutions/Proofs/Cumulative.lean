/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Vectors
public import Whittle.Support.Fluid

/-! # Cumulative coordinates, adjacent states and the marginal allocation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ} {m : V d} {α : ℝ} {i j : State d}

def before (m : V d) (i : State d) := ∑ k ∈ Iio i, m k
def through (m : V d) (i : State d) := ∑ k ∈ Iic i, m k
def Straddles (α : ℝ) (m : V d) (i : State d) : Prop := before m i ≤ α ∧ α ≤ through m i

theorem through_eq (m : V d) (i : State d) : through m i = before m i + m i := by
  have hs : Iic i = insert i (Iio i) := by
    ext k
    simp [le_iff_eq_or_lt]
  rw [through,hs,sum_insert (by simp),add_comm,before]

theorem adjacent (h : j.val = i.val + 1) : i < j := by rw [Fin.lt_def]; omega

theorem before_adj (m : V d) (h : j.val = i.val + 1) : before m j = through m i := by
  have hs : Iio j = Iic i := by ext k; rw [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def]; omega
  rw [before,hs,through]

theorem simplex.through_le (hm : simplex m) (h : i < j) :
    through m i ≤ before m j := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hm.1 k)
  exact fun k hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt h)

theorem simplex.mono_before (hm : simplex m) : Monotone (before m) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (Iio_subset_Iio h) fun k _ _ => hm.1 k

theorem simplex.mono_through (hm : simplex m) : Monotone (through m) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr h) fun k _ _ => hm.1 k

theorem simplex.strict_through (hm : simplex m) (hp : ∀ i, 0 < m i) : StrictMono (through m) :=
  fun i j h => (hm.through_le h).trans_lt (by rw [through_eq]; exact lt_add_of_pos_right _ (hp j))

theorem simplex.strict_before (hm : simplex m) (hp : ∀ i, 0 < m i) : StrictMono (before m) :=
  fun i j h => lt_of_lt_of_le (by rw [through_eq]; exact lt_add_of_pos_right _ (hp i))
    (hm.through_le h)

theorem through_last (hm : simplex m) (hi : i.val + 1 = d) : through m i = 1 := by
  have he : Iic i = univ := by ext k; simp only [mem_Iic,mem_univ,iff_true,Fin.le_def]; omega
  rw [through,he]
  exact hm.2

theorem before_first (m : V d) (hi : i.val = 0) : before m i = 0 := by
  have he : Iio i = ∅ := by ext k; simp [Fin.lt_def,hi]
  rw [before,he,sum_empty]

theorem simplex.dimension (hm : simplex m) : 0 < d := by
  by_contra! h
  have hz := hm.2
  obtain rfl := Nat.eq_zero_of_le_zero h
  simp [mass,State] at hz

theorem has_next (hm : simplex m) (hi : through m i < 1) :
    ∃ j : State d, j.val = i.val + 1 := by
  have h : i.val + 1 ≠ d := fun he => hi.ne (through_last hm he)
  exact ⟨⟨i.val+1,by omega⟩,rfl⟩

theorem has_prev (hi : 0 < before m i) : ∃ j : State d, i.val = j.val + 1 := by
  have h : i.val ≠ 0 := fun he => hi.ne' (before_first m he)
  exact ⟨⟨i.val-1,by omega⟩, by simp; omega⟩

theorem straddles_exists (hm : simplex m) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    ∃ i, Straddles α m i := by
  classical
  let r : State d := ⟨d-1,by have := hm.dimension; omega⟩
  have hr : through m r = 1 := through_last hm (by have := hm.dimension; simp [r]; omega)
  let s := univ.filter (fun i => α ≤ through m i)
  obtain ⟨i,hi,hmin⟩ := exists_min_image s id ⟨r,mem_filter.mpr
    ⟨mem_univ _,ha'.trans_eq hr.symm⟩⟩
  refine ⟨i,?_,(mem_filter.mp hi).2⟩
  by_contra! hl
  obtain ⟨j,hj⟩ := has_prev (ha.trans_lt hl)
  rw [before_adj m hj] at hl
  exact (adjacent hj).not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,hl.le⟩))

end Whittle
