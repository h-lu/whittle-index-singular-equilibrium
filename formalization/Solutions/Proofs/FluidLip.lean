/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VectorBounds
public import Solutions.Proofs.FluidMass

/-! # Global Lipschitz estimates for the priority mean, reward and other linear costs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {D : Arm d}
namespace Support
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def costBound (f : State d → Bool → E) : ℝ := (∑ i, ∑ a, ‖f i a‖) * (d+2)

omit [NormedSpace ℝ E] in
theorem costBound_nonneg (f : State d → Bool → E) : 0 ≤ costBound f :=
  mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem weighted_diff (f : State d → Bool → E) (α β : ℝ) (m p : V d) :
    ‖(∑ i, ∑ a, priorityMass α m i a • f i a) -
      ∑ i, ∑ a, priorityMass β p i a • f i a‖ ≤ costBound f * (|α-β| + ‖m-p‖) := by
  simp only [costBound,← sum_sub_distrib,← sub_smul,sum_mul,mul_assoc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (priority_diff _ _ _ _ _ _) (norm_nonneg _)

end Support
namespace Arm

theorem fluid_weighted (D : Arm d) (α : ℝ) (m : V d) :
    D.fluid α m = ∑ i, ∑ a, priorityMass α m i a • D.row i a := by
  simp only [Fintype.sum_bool,priority_true,priority_false,fluid]
  exact sum_congr rfl fun _ _ => add_comm ..

def Lip (D : Arm d) (L : ℝ) : Prop :=
  0 < L ∧ ∀ α β m p, ‖D.fluid α m - D.fluid β p‖ + |D.priorityReward α m - D.priorityReward β p| ≤
      L * (|α - β| + ‖m - p‖)

theorem lip (D : Arm d) : ∃ L : ℝ, D.Lip L := by
  let r := fun (i : State d) (a : Bool) => D.r a i
  have hp := add_nonneg (costBound_nonneg D.row) (costBound_nonneg r)
  refine ⟨1 + (costBound D.row + costBound r), add_pos_of_pos_of_nonneg one_pos hp,?_⟩
  intro α β m p
  rw [fluid_weighted,fluid_weighted,← priority_payoff,← priority_payoff,← Real.norm_eq_abs]
  refine (add_le_add (weighted_diff D.row α β m p) (weighted_diff r α β m p)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (lt_one_add _).le (by positivity)

theorem Lip.fluid {L : ℝ} (h : D.Lip L) (α β : ℝ) (m p : V d) :
    ‖D.fluid α m - D.fluid β p‖ ≤ L * (|α-β| + ‖m-p‖) :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (h.2 _ _ _ _)

theorem Lip.reward {L : ℝ} (h : D.Lip L) (α β : ℝ) (m p : V d) :
    |D.priorityReward α m - D.priorityReward β p| ≤ L * (|α-β| + ‖m-p‖) :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (h.2 _ _ _ _)

theorem fluid_continuous (D : Arm d) (q : ℝ) : Continuous (D.fluid q) := by
  obtain ⟨L,hL⟩ := D.lip
  have hf : LipschitzWith ⟨L,hL.1.le⟩ (D.fluid q) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,sub_self,abs_zero,zero_add] using! hL.fluid q q x y
  exact hf.continuous

end Arm
end Whittle
