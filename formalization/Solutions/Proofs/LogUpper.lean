/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogScales
public import Solutions.Proofs.LogComparison
public import Solutions.Proofs.LogSum

/-! # Summing deterministic deviations before the tracking error becomes large -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (log log_pos)
open Finset Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {π : CountLaw 4}

def short (b : Budget) (m : Counts 4) := max (shortage (proportions b m)) 0

theorem short_le (v : V 4) : max (shortage v) 0 ≤ ‖v - cut.p‖ := by
  apply max_le _ (norm_nonneg _)
  refine le_trans ?_ (abs_coord _ 0)
  change cut.q - v 0 ≤ |v 0 - cut.q|
  rw [abs_sub_comm]
  exact le_abs_self _

theorem next_short (x : Pop 4 b) (k : ℕ) :
    (arm.nextW b)^[k] (short b) (counts x) ≤
      arm.run wip (fun _ y => ‖comp y - map^[k] (comp x)‖) k [] x + ‖map^[k] (comp x) - cut.p‖ := by
  let p := map^[k] (comp x)
  have h (_ : Past 4 b) (y : Pop 4 b) : short b (counts y) ≤ ‖comp y - p‖ + ‖p - cut.p‖ :=
    (short_le _).trans (norm_sub_le_norm_sub_add_norm_sub _ p _)
  have ht := Arm.run_mono stochastic wip h k [] x
  rw [arm.run_test (short b),Arm.run_add,Arm.run_const stochastic] at ht
  exact ht

theorem stationary_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Budget, lattice b → ∀ π, arm.StationaryW b π →
      (∫ m, short b m ∂π.toMeasure) ≤ C * invLog b := by
  obtain ⟨L,C,hL,hC,H⟩ := track_lattice
  have hl := log_pos hL
  have hL' : 0 < L := by linarith
  have hl' := sub_pos.mpr hL
  let K := C * L / (L-1) + 1002
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K * (2*log L),by positivity,?_⟩
  intro b hb π hπ
  have he (x : Pop 4 b) :
      ∑ k ∈ range (span b L), (arm.nextW b)^[k] (short b) (counts x) ≤ K := by
    refine (sum_le_sum (fun k _ => (next_short x k).trans
      (add_le_add_left (H b hb x k) _))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (error_sum b hL hC) (orbit_partial (counts_valid x).simplex _)
  have hm : span b L * (∫ m, short b m ∂π.toMeasure) ≤ K := by
    rw [← hπ.sum_iterate (short b) (span b L) id]
    have ht : ∫ _ : Counts 4, K ∂π.toMeasure = K := by simp
    refine le_trans ?_ ht.le
    apply integral_mono_ae (hπ.onSet.integrable _) (integrable_const _)
    filter_upwards [hπ.onSet.ae] with m h
    obtain ⟨x,rfl⟩ := (mem_countSet.mp h).lift
    exact he x
  have hn : 0 ≤ ∫ m, short b m ∂π.toMeasure := integral_nonneg fun _ => le_max_right _ _
  rw [invLog,← div_eq_mul_inv,le_div_iff₀ b.log_pos]
  refine (mul_le_mul_of_nonneg_left (span_low b hL) hn).trans ?_
  rw [← mul_assoc,mul_comm _ (span b L : ℝ)]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end LogArm
end Whittle
