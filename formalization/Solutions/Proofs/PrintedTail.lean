/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedCosts
public import Solutions.Proofs.PrintedContraction
public import Solutions.Proofs.RayPrice

/-! # The deterministic tail estimate and divergence of the misplaced window -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Printed
variable {x : V 3}

theorem f_contract (t : Bool) (hx : x ∈ tangent 3) :
    l1 ((cut t).f (arm t) 0 x) ≤ 56/100 * l1 x := by
  have h := singular t
  obtain ⟨r,⟨hm,ha,hb⟩,hr⟩ := (((h.local_ray (standard t) hx 0).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  have hp : 0 < r := hr
  have hs := h.fluid_scale hp.le hm ha.le hb.le
  rw [mul_zero,add_zero] at hs
  have hc := contract t _ ⟨h.1.1.le,h.1.2.1.le⟩ _ _ hm h.1.simplex
  rw [hs,h.1.2.2.2,add_sub_cancel_left,add_sub_cancel_left,l1_smul,l1_smul,
    abs_of_pos hp,mul_left_comm] at hc
  exact le_of_mul_le_mul_left hc hp

theorem H_eq (t : Bool) (x : V 3) : dot (cut t).H x = x 0 := by
  norm_num [dot,Fin.sum_univ_three,Cut.H,Cut.high,bit,cut_j]

theorem w_eq (t : Bool) (x : V 3) :
    (cut t).w 0 x = max (x 0) 0 • e 0 + max (-x 0) 0 • e 1 := by
  rw [Cut.w,H_eq,cut_j,cut_ell,sub_zero,zero_sub]

theorem wCost_eq (t : Bool) (x : V 3) :
    (cut t).wCost (arm t) (middle t) 0 x =
      max (x 0) 0 * changeCost t 0 + max (-x 0) 0 * changeCost t 1 := by
  rw [Cut.wCost,cost_eq,w_eq,dot_add,dot_smul,dot_smul,dot_e,dot_e]

theorem wCost_bound (t : Bool) (hx : x ∈ tangent 3) :
    (cut t).wCost (arm t) (middle t) 0 x ≤ (3845/10000/2) * l1 x := by
  obtain ⟨ha,hb⟩ := cost_small t
  rw [cost_eq] at ha hb
  rw [wCost_eq]
  have ht := l1_tangent_coord hx 0
  cases le_total 0 (x 0) with
  | inl h =>
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,add_zero]
    rw [abs_of_nonneg h] at ht
    linarith only [mul_le_mul_of_nonneg_left ha h,ht]
  | inr h =>
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_mul,zero_add]
    rw [abs_of_nonpos h] at ht
    linarith only [mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr h),ht]

theorem tail (t : Bool) (hx : x ∈ tangent 3) (hl : l1 x < 366/10000) :
    (cut t).DW (arm t) (middle t) x < 161/10000 := by
  let f := (cut t).f (arm t) 0
  have hm (n : ℕ) : f^[n] x ∈ tangent 3 := (cut t).f_pow_mem (stochastic t) 0 hx n
  have hc (n : ℕ) : l1 (f^[n] x) ≤ (56/100)^n * (366/10000) := by
    induction n with
    | zero => simpa using hl.le
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (f_contract t (hm n)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hs := (singular t).ray_sum (standard t) (uniform t) (middle t) hx
  have hn : (0:ℝ) ≤ 56/100 := by norm_num
  have hj : (56:ℝ)/100 < 1 := by norm_num
  refine lt_of_le_of_lt (hs.tsum_le_tsum (fun n => (wCost_bound t (hm n)).trans
    (mul_le_mul_of_nonneg_left (hc n) (by norm_num)))
    (((summable_geometric_of_lt_one hn hj).mul_right _).mul_left _)) ?_
  rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one hn hj]
  norm_num

theorem diverge (B : ℕ → Budget) (hn : Tendsto (fun n => (B n).N) atTop atTop)
    (ha : ∀ n, (B n).alpha = 2/5) :
    Tendsto (fun n => (B n).beta (cut false).q) atTop atTop := by
  simp only [Budget.beta_eq,ha,Budget.t,inv_inv]
  exact (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).atTop_mul_const
    (sub_pos.mpr cut_below)

end Printed
end Whittle
