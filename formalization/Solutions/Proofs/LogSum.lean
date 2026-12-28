/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogPotential

/-! # Uniform summability of the deterministic orbit deviations (3.6) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support.Logarithmic
namespace LogArm
variable {m : V 4}

theorem distance_bound (hm : simplex m) :
    ‖m-cut.p‖ ≤ 2*(|xy m 0|+|xy m 1|+|discrepancy m|) := by
  have hs := hm.2
  rw [mass,Fin.sum_univ_four] at hs
  have h0 : m 0 - cut.p 0 = -xy m 0 := by simp [xy,shortage,cut]
  have h1 : m 1 - cut.p 1 = (1/8)*xy m 1 + discrepancy m := by
    norm_num [cut,xy,discrepancy]; ring
  have h2 : m 2 - cut.p 2 = (7/8)*xy m 1 - discrepancy m := by
    norm_num [cut,xy,discrepancy]; ring
  have h3 : m 3 - cut.p 3 = xy m 0 - xy m 1 := by
    norm_num [cut,xy,shortage]; linarith
  refine (norm_le_l1 _).trans ?_
  rw [Fin.sum_univ_four]
  simp only [PiLp.sub_apply,h0,h1,h2,h3,abs_neg]
  have ha := abs_add_le ((1/8)*xy m 1) (discrepancy m)
  have hb := abs_sub ((7/8)*xy m 1) (discrepancy m)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/8)] at ha
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 7/8)] at hb
  linarith [abs_sub (xy m 0) (xy m 1)]

theorem distance_drop (hm : simplex m) (hd : discrepancy m = 0) :
    ‖m-cut.p‖ ≤ 2 * (potential m - potential (map m)) := by
  have h := distance_bound hm
  rw [hd,abs_zero,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (energy_step hm hd) (by norm_num))

theorem orbit_simplex (hm : simplex m) (n : ℕ) : simplex (map^[n] m) :=
  Dynamics.iterate_simplex (fun _ => map_simplex) n hm

theorem orbit_partial (hm : simplex m) (n : ℕ) :
    ∑ k ∈ range n, ‖map^[k] m-cut.p‖ ≤ 1002 := by
  cases n with
  | zero => norm_num
  | succ n =>
    let V := fun k : ℕ => potential (map^[k+1] m)
    have he (k) : ‖map^[k+1] m - cut.p‖ ≤ 2 * (V k - V (k+1)) := by
      have hd : discrepancy (map^[k+1] m) = 0 := by
        rw [Function.iterate_succ_apply',map_disc]
      unfold V
      rw [Function.iterate_succ_apply' map (k+1)]
      exact distance_drop (orbit_simplex hm _) hd
    rw [sum_range_succ', Function.iterate_zero_apply]
    refine (add_le_add (sum_le_sum (s := range n) fun i _ => he i) (hm.dist p_simplex)).trans ?_
    rw [← mul_sum,sum_range_sub' V]
    have h₀ : V 0 ≤ 500 := (potential_bounds (orbit_simplex hm _)).2
    have h₁ : 0 ≤ V n := (potential_bounds (orbit_simplex hm _)).1
    linarith

theorem orbit_sum (hm : simplex m) :
    Summable (fun n : ℕ => ‖map^[n] m - cut.p‖) ∧
    (∑' n : ℕ, ‖map^[n] m-cut.p‖) ≤ 1002 :=
  ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) (orbit_partial hm),
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (orbit_partial hm)⟩

theorem pointwise : arm.Pointwise cut.q cut.p :=
  fun _ hm => tendsto_iff_norm_sub_tendsto_zero.mpr (orbit_sum hm).1.tendsto_atTop_zero

end LogArm
end Whittle
