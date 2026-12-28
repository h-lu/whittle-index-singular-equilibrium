/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SignedRounding
public import Solutions.Proofs.UniformWindow

/-! # Existence and support preservation for near integer actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {x u : V d} {ν R r K : ℝ}

namespace Cut

theorem signed_abs (C : Cut d) (i) : |C.s i| = 1 := by
  cases hi : C.high i <;> norm_num [s,H,bit,hi,natReal]

theorem Singular.signed_quota (h : C.Singular D) (hu : u ∈ C.actions (b.beta C.q) (C.X b m)) :
    dot C.s (b.t⁻¹ • u) = (b.K:ℝ) - ∑ i, C.H i * m i := by
  have hh := h.signed_X b m
  rw [← hu.2,Budget.alpha] at hh
  simp only [dot,proportions,vec_apply,← mul_div_assoc,← sum_div,← sub_div] at hh
  rw [dot_smul,← mul_right_inj' b.t_pos.ne',mul_inv_cancel_left₀ b.t_pos.ne',
    ← mul_right_inj' b.t_pos.ne',dot,hh,← mul_assoc,← sq,b.t_sq,div_eq_inv_mul]

theorem signed_int (C : Cut d) (b : Budget) (m : Counts d) :
    ∃ k : ℤ, (b.K:ℝ) - ∑ i, C.H i * m i = k := by
  let f (i) : ℤ := if C.high i then m i else 0
  refine ⟨(b.K:ℤ)-∑ i, f i,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  cases hi : C.high i <;> simp [H,bit,hi,f]

theorem Singular.near_exists (h : C.Singular D) (hm : ValidCounts b m)
    (hu : u ∈ C.actions (b.beta C.q) (C.X b m)) (hc : ∀ i, b.t*u i ≤ proportions b m i) :
    ∃ l, NearRound C b m l u := by
  have hz (i) : 0 ≤ (b.t⁻¹ • u) i := by
    rw [PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr b.t_pos).le (hu.1 _)
  obtain ⟨k,hk⟩ := rounding.exists_counts hz C.signed_abs (h.signed_quota hu) (C.signed_int b m)
  have hl (i) : k i ≤ m i := by
    apply hk.capacity
    rw [PiLp.smul_apply,smul_eq_mul,inv_mul_le_iff₀ b.t_pos,← mul_le_mul_iff_right₀ b.t_pos,
      ← mul_assoc,← sq,b.t_sq,← div_eq_inv_mul]
    exact hc i
  refine ⟨C.changes m k,(h.U_iff hm (C.changes_le hl)).mp ⟨C.U_nonneg _ _ _,?_⟩,?_⟩
  · have he : C.U b m (C.changes m k) = b.t • vec (fun i => (k i:ℝ)) := by
      ext i
      rw [U,vec_apply,C.changes_inv hl,PiLp.smul_apply,smul_eq_mul,vec_apply]
    rw [he,dot_smul,hk.1,← h.signed_quota hu,dot_smul,mul_inv_cancel_left₀ b.t_pos.ne',hu.2]
  · rwa [C.changes_inv hl]

theorem Singular.near_capacity (h : C.Singular D) (hS : D.Standard) (K : ℝ) (hk : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : Budget, b.t ≤ r → ∀ m : Counts d, ‖C.X b m‖ ≤ r / b.t →
      ∀ u : V d, ‖u‖ ≤ K*(1+‖C.X b m‖) → ∀ i, b.t*u i ≤ proportions b m i := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => C.p i) ⟨C.j,mem_univ _⟩
  have hp := h.1.pos hS.1 hS.2.1 j
  let r := C.p j / (1+2*K)
  refine ⟨r,by unfold r; positivity,?_⟩
  intro b ht m hm u hu i
  have he : (1+2*K)*r = C.p j := mul_div_cancel₀ _ (by positivity)
  have hx := (le_div_iff₀ b.t_pos).mp hm
  have hl := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((abs_coord u i).trans hu)) b.t_pos.le
  have hy := mul_le_mul_of_nonneg_left (abs_le.mp (abs_coord (C.X b m) i)).1 b.t_pos.le
  rw [← C.restore b m,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linarith only [he,hj i (mem_univ _),hl,hy,hx,mul_le_mul_of_nonneg_left ht hk.le,
    mul_le_mul_of_nonneg_left hx hk.le]

end Cut

namespace Support.NearRound
variable (H : NearRound C b m l u)
include H

theorem approx (hu : u ∈ C.actions (b.beta C.q) (C.X b m)) (i) :
    |C.U b m l i-u i| ≤ b.t ∧ (u i = 0 → C.U b m l i = 0) := by
  have hz (j) : 0 ≤ (b.t⁻¹ • u) j := by
    rw [PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr b.t_pos).le (hu.1 _)
  have he := H.2.error hz i
  rw [PiLp.smul_apply,smul_eq_mul] at he
  have hb := mul_le_mul_of_nonneg_left he.le b.t_pos.le
  rw [← abs_of_pos b.t_pos,← abs_mul,abs_of_pos b.t_pos,mul_sub,mul_inv_cancel_left₀ b.t_pos.ne',
    mul_one] at hb
  rw [Cut.U,vec_apply]
  refine ⟨hb,fun hi => ?_⟩
  have hc := H.2.capacity (i := i) (k := 0) (by simp [hi])
  simp [Nat.eq_zero_of_le_zero hc]

theorem norm (hu : u ∈ C.actions (b.beta C.q) (C.X b m)) :
    ‖C.U b m l-u‖ ≤ d*b.t := by
  refine (norm_le_l1 _).trans ?_
  simpa only [PiLp.sub_apply,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => (H.approx hu i).1

end Support.NearRound
end Whittle
