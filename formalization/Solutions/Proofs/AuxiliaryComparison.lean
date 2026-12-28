/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AuxiliaryMean
public import Solutions.Proofs.VarianceIndex

/-! # Arbitrary initial laws and transient periods in the comparison of average total slack -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Variance Finset
namespace Support.Coins
variable {b : Budget} (π : Policy 4 b) (ι : Initial 4 b)

theorem sum_lower {n : ℕ} (hn : 1 ≤ n) :
    errorAt π ι 0 ≤ ∑ k ∈ range n, errorAt π ι k := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (error_nonneg π ι hn))

theorem lower : JN b ≤ liminf (total π ι) atTop := by
  obtain ⟨A,_,hA⟩ := potential_bound b
  have he : Tendsto (fun n : ℕ => JN b + (errorAt π ι 0 - A)/n) atTop (𝓝 (JN b)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := errorAt π ι 0 - A)).div_atTop tendsto_natCast_atTop_atTop).const_add (JN b)
  refine he.liminf_eq.ge.trans (liminf_le_liminf ?_ he.isBoundedUnder_ge
    (total_bounded π ι).1.isCoboundedUnder_ge)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [total_eq π ι hn]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (sum_lower π ι hn) (le_of_abs_le (hA π ι n))) (Nat.cast_nonneg _))

theorem sum_upper {n : ℕ} {C : ℝ} (h : ∀ k, 2 ≤ k → errorAt π ι k ≤ C) (hn : 2 ≤ n) :
    ∑ k ∈ range n, errorAt π ι k ≤ n*C + ((∑ k ∈ range 2, errorAt π ι k)-2*C) := by
  induction n,hn using Nat.le_induction with
  | base => push_cast; linarith
  | succ n hn ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [h n hn]

theorem upper {C : ℝ} (h : ∀ k, 2 ≤ k → errorAt π ι k ≤ C) :
    limsup (total π ι) atTop ≤ JN b + C := by
  obtain ⟨A,_,hA⟩ := potential_bound b
  let M := ((∑ k ∈ range 2, errorAt π ι k)-2*C)+A
  have he : Tendsto (fun n : ℕ => JN b + C + M/n) atTop (𝓝 (JN b+C)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := M)).div_atTop tendsto_natCast_atTop_atTop).const_add (JN b+C)
  refine (limsup_le_limsup ?_ (total_bounded π ι).2.isCoboundedUnder_le
    he.isBoundedUnder_le).trans_eq he.limsup_eq
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [total_eq π ι (by omega),add_assoc,add_le_add_iff_left,div_le_iff₀ hp,add_mul,
    div_mul_cancel₀ _ hp.ne']
  unfold M
  linarith only [sum_upper π ι h hn,(abs_le.mp (hA π ι n)).1]

end Support.Coins

open Support.Coins in
theorem Proofs.auxiliaryComparison : AuxiliaryComparisonGoal :=
  ⟨Variance.zero_cost,fun _ π ι =>
    ⟨Support.Coins.lower π ι,fun _ hk => conditional π ι hk⟩⟩

end Whittle
