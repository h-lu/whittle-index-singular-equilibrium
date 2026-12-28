/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NearCounts

/-! # Correcting an allocation to the exact activation fraction within capacities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ} {m p a : V d} {α q : ℝ}
namespace Arm

theorem allocation_mass (hm : ∀ i, 0 ≤ m i) (ha : α ≤ mass m) :
    (∀ i, 0 ≤ allocation α m i) ∧ ∑ i, allocation α m i = max α 0 := by
  refine ⟨fun i => le_min (hm i) (le_max_right _ _),?_⟩
  rcases le_or_gt α 0 with hl|hl
  · rw [max_eq_right hl]
    apply sum_eq_zero
    intro i _
    have hb : 0 ≤ before m i := sum_nonneg (fun j _ => hm j)
    rw [allocation,← before,max_eq_right (sub_nonpos.mpr (hl.trans hb)),min_eq_right (hm i)]
  rw [max_eq_left hl.le]
  have hd : 0 < d := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simp [mass,State] at ha
    exact hl.not_ge ha
  let r : State d := ⟨d-1,by omega⟩
  have hr : through m r = mass m := by
    rw [through,show Iic r = univ by
      ext j
      simp only [mem_Iic,mem_univ,iff_true,Fin.le_def,r]
      omega]
    rfl
  let s := univ.filter (fun i => α ≤ through m i)
  obtain ⟨i,hi,hmin⟩ := exists_min_image s id
    ⟨r,mem_filter.mpr ⟨mem_univ _,ha.trans_eq hr.symm⟩⟩
  have hs : Straddles α m i := by
    refine ⟨?_,(mem_filter.mp hi).2⟩
    by_contra! hh
    obtain ⟨j,hj⟩ := has_prev (hl.trans hh)
    rw [before_adj m hj] at hh
    exact (adjacent hj).not_ge (hmin j (mem_filter.mpr ⟨mem_univ _,hh.le⟩))
  have hb (i j : State d) (h : i < j) : through m i ≤ before m j :=
    sum_le_sum_of_subset_of_nonneg (fun k hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt h))
      (fun k _ _ => hm k)
  have he (j : State d) : allocation α m j =
      (if j < i then m j else 0) + if j = i then α-before m i else 0 := by
    rcases lt_trichotomy j i with hj|hj|hj
    · simp [hj,hj.ne,full_of_le ((hb _ _ hj).trans hs.1)]
    · subst j; simp [hs.alloc]
    · have ht : allocation α m j = 0 := by
        rw [allocation,← before,max_eq_right (sub_nonpos.mpr (hs.2.trans (hb _ _ hj))),
          min_eq_right (hm j)]
      simp [hj.not_gt,hj.ne',ht]
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,show (univ.filter (· < i)) = Iio i by ext; simp,
    sum_ite_eq',ite_eq_left (mem_univ i)]
  unfold before
  ring

def corrected (p a : V d) (q α : ℝ) :=
  vec fun i => a i + allocation (α-q) (p-a) i - allocation (q-α) a i

theorem correction (hp : simplex p) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ p i) (hq : mass a = q)
    (hl : 0 ≤ α) (hu : α ≤ 1) : mass (corrected p a q α) = α ∧
    ∀ i, 0 ≤ corrected p a q α i ∧ corrected p a q α i ≤ p i ∧
      |corrected p a q α i - a i| ≤ |α-q| := by
  obtain ⟨hi,hi'⟩ := allocation_mass (m := p-a) (α := α-q)
    (fun i => sub_nonneg.mpr (ha i).2)
    (by rw [mass_sub,hp.2,hq]; linarith)
  obtain ⟨hj,hj'⟩ := allocation_mass (m := a) (α := q-α) (fun i => (ha i).1) (by rw [hq]; linarith)
  refine ⟨?_,?_⟩
  · simp only [mass,corrected,vec_apply,sum_sub_distrib,sum_add_distrib,hi',hj']
    unfold mass at hq
    rcases le_total q α with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; linarith
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; linarith
  intro i
  have hb := allocation_le (α-q) (p-a) i
  rw [PiLp.sub_apply] at hb
  have hc := allocation_le (q-α) a i
  rw [corrected,vec_apply]
  have hi'' := single_le_sum (s := univ) (fun j _ => hi j) (mem_univ i)
  have hj'' := single_le_sum (s := univ) (fun j _ => hj j) (mem_univ i)
  rw [hi'] at hi''
  rw [hj'] at hj''
  have h₁ := hi''.trans (max_le (le_abs_self _) (abs_nonneg _))
  have h₂ := hj''.trans (max_le (le_abs_self _) (abs_nonneg _))
  rw [abs_sub_comm] at h₂
  exact ⟨by linarith only [hc,hi i],by linarith only [hb,hj i],abs_le.mpr
    ⟨by linarith only [hi i,h₂],by linarith only [hj i,h₁]⟩⟩

end Arm
end Whittle
