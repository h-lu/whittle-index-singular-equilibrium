/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SignedPrice
public import Solutions.Proofs.IntegerActions
public import Whittle.Support.Rounding

/-! # Signed integer rounding on the side of the quota deficit -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Cut
variable {d : ℕ} {z s : V d} {T : ℝ} {l : Counts d}
namespace rounding

def floors (z : V d) := vec fun i => (⌊z i⌋₊ : ℝ)

theorem integral (hs : ∀ i, |s i| = 1) (z : V d) :
    ∃ n : ℤ, dot s (floors z) = n := by
  have he (i) : ∃ n : ℤ, s i = n := by
    rcases (abs_eq zero_le_one).mp (hs i) with h|h
    · exact ⟨1,by simpa only [Int.cast_one]⟩
    · exact ⟨-1,by simpa only [Int.cast_neg,Int.cast_one]⟩
  choose n hn using he
  refine ⟨∑ i, n i * (⌊z i⌋₊ : ℤ),?_⟩
  simp only [dot,floors,vec_apply,Int.cast_sum,Int.cast_mul,Int.cast_natCast,← hn]

theorem count (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, |s i| = 1) (ht : dot s z = T) :
    let δ := T-dot s (floors z)
    |δ| ≤ ((univ.filter (fun i => s i = orientation δ ∧ floors z i < z i)).card : ℝ) := by
  intro δ
  have hd : δ = ∑ i, s i*(z i - floors z i) := by
    simp only [δ,← ht,dot,mul_sub,sum_sub_distrib]
  rw [← orientation_mul,← sum_boole]
  conv_lhs => rhs; rw [hd]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hl : floors z i ≤ z i := Nat.floor_le (hz i)
  have hu : z i < floors z i + 1 := Nat.lt_floor_add_one _
  have he := orientation_square δ
  by_cases h : s i = orientation δ
  · rw [h,← mul_assoc,he,one_mul]
    split
    · linarith
    next hp => exact sub_nonpos.mpr (le_of_not_gt fun hf => hp ⟨rfl,hf⟩)
  · have hn : s i = -orientation δ := by
      by_cases hd' : 0 ≤ δ
      · rw [orientation,ite_eq_left hd'] at h ⊢
        exact ((abs_eq zero_le_one).mp (hs i)).resolve_left h
      · rw [orientation,ite_eq_right hd'] at h ⊢
        rw [neg_neg]
        exact ((abs_eq zero_le_one).mp (hs i)).resolve_right h
    rw [ite_eq_right (fun hp => h hp.1),hn,← mul_assoc,mul_neg,he,neg_one_mul]
    exact neg_nonpos.mpr (sub_nonneg.mpr hl)

theorem exists_counts (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, |s i| = 1) (ht : dot s z = T)
    (hi : ∃ k : ℤ, T = k) : ∃ l, rounding z s T l := by
  let δ := T-dot s (floors z)
  let A := univ.filter (fun i => s i = orientation δ ∧ floors z i < z i)
  obtain ⟨k,hk⟩ := hi
  obtain ⟨j,hj⟩ := integral hs z
  let n := (k-j).natAbs
  have hn : (n : ℝ) = |δ| := by
    rw [show δ = (↑(k-j) : ℝ) by rw [Int.cast_sub,← hk,← hj],Nat.cast_natAbs,Int.cast_abs]
  have hm : n ≤ A.card := by
    rw [← Nat.cast_le (α := ℝ),hn]
    exact count hz hs ht
  obtain ⟨a,ha,he⟩ := exists_subset_card_eq hm
  have ha' (i) (h : i ∈ a) : s i = orientation δ ∧ floors z i < z i :=
    (mem_filter.mp (ha h)).2
  refine ⟨fun i => ⌊z i⌋₊ + if i ∈ a then 1 else 0,?_,?_⟩
  · have hu : ∑ i ∈ a, s i = (n:ℝ)*orientation δ := by
      rw [sum_congr rfl (fun i hi => (ha' i hi).1),sum_const,he,nsmul_eq_mul]
    simp only [dot,vec_apply,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,
      mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_mem,univ_inter,hu,hn]
    rw [← orientation_mul, mul_right_comm, orientation_square,one_mul]
    change dot s (floors z) + δ = T
    exact add_sub_cancel _ _
  · intro i
    by_cases h : i ∈ a
    · refine Or.inr ⟨by simp [h],(ha' i h).2,?_⟩
      change 0 < s i * δ
      rw [(ha' i h).1,orientation_mul,← hn,← he]
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,h⟩)
    · exact Or.inl (by simp [h])

theorem error (h : rounding z s T l) (hz : ∀ i, 0 ≤ z i) (i) :
    |(l i : ℝ) - z i| < 1 := by
  have ha := Nat.floor_le (hz i)
  have hb := Nat.lt_floor_add_one (z i)
  rcases h.2 i with he|⟨he,_,_⟩
  · rw [he,abs_lt]; constructor <;> linarith
  · rw [he,Nat.cast_add,Nat.cast_one,abs_lt]
    simp only [vec_apply] at *
    constructor <;> linarith

theorem capacity (h : rounding z s T l) {i} {k : ℕ} (hk : z i ≤ k) :
    l i ≤ k := by
  rcases h.2 i with he|⟨he,hh,_⟩
  · exact he.le.trans (Nat.floor_le_of_le hk)
  · rw [he]
    exact Nat.succ_le_of_lt (by exact_mod_cast
      ((show (⌊z i⌋₊ : ℝ) < z i from hh).trans_le hk))

end rounding
end Whittle
