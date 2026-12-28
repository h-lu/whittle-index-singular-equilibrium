/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogAlternative
public import Solutions.Proofs.ChangeMass
public import Solutions.Proofs.HardOptimal
public import Solutions.Proofs.Loss

/-! # Cost of absolute shortage for the unrestricted optimum -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {b : Budget}

theorem Arm.hard_occupation {d : ℕ} {D : Arm d} (hD : D.Stochastic) (ι : Initial d b) :
    ∃ law, D.StationaryOccupation b law ∧
      D.hard b ι = ∫ z, countReward D b z.1 z.2 ∂law.toMeasure := by
  obtain ⟨_,_,_,h⟩ := Proofs.finiteMDP d D hD b
  exact (h ι).2.2

theorem Arm.StationaryOccupation.next_integral {d : ℕ} {D : Arm d}
    {ρ : PMF (Pair d)} (H : D.StationaryOccupation b ρ) (f : Counts d → ℝ) :
    ∫ z, f z.1 ∂ρ.toMeasure = ∫ z, countNext D b f z ∂ρ.toMeasure := by
  rw [H.onSet.real,H.onSet.real,H.test]

namespace LogArm

theorem high_mass (p : V 4) : dot cut.H p = p 0 := by
  norm_num [dot,Fin.sum_univ_four,cut,Cut.H,Cut.high,bit]

theorem short_slack {a : ℝ} (ha : 0 ≤ a) (hc : ∀ i, a ≤ cut.cost arm (1/2) i)
    (hb : lattice b) {z : Pair 4} (hz : Feasible b z.1 z.2) :
    a * |shortage (proportions b z.1)| ≤ slackCost arm (1/2) b z := by
  rw [shortage,← high_mass,← hb.alpha]
  exact Cut.slack_lower singular standard strict.mem ha hc hz

theorem optimum_lower :
    ∃ u : ℝ, 0 < u ∧ ∀ b : Budget, lattice b → ∀ ι, u*b.t ≤ arm.lossOpt b ι := by
  obtain ⟨c,hc,he⟩ := all_shortage
  obtain ⟨a,ha,hm⟩ := strict.minimum
  refine ⟨a*c,mul_pos ha hc,?_⟩
  intro b hb ι
  obtain ⟨ρ,H,hv⟩ := Arm.hard_occupation stochastic ι
  let f := fun m => |shortage (proportions b m)|
  have hi : c * b.t ≤ ∫ z, f z.1 ∂ρ.toMeasure := by
    rw [H.next_integral]
    have h : ∫ _ : Pair 4, c*b.t ∂ρ.toMeasure = c*b.t := by simp
    refine h.symm.trans_le (integral_mono_ae (integrable_const _)
      (H.onSet.integrable _) ?_)
    filter_upwards [H.onSet.ae] with z hz
    obtain ⟨x,u,h₁,h₂⟩ := (mem_pairSet.mp hz).joint_lift
    have h' : executed x u = z := Prod.ext h₁ h₂
    rw [← h',countNext_eq]
    exact he _ _ _
  have hl : ∫ z, a * f z.1 ∂ρ.toMeasure ≤ ∫ z, slackCost arm (1/2) b z ∂ρ.toMeasure := by
    apply integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
    filter_upwards [H.onSet.ae] with z hz
    exact short_slack ha.le hm hb (mem_pairSet.mp hz)
  rw [integral_const_mul,H.mean_slack stochastic,hb.alpha,← singular.value standard strict.mem] at hl
  rw [Arm.lossOpt,hb.alpha,hv,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hi ha.le).trans hl

theorem alt_upper (hb : lattice b) (ι : Initial 4 b) :
    altLoss b ι ≤ 3 * altBound * b.t := by
  obtain ⟨π,H,hv⟩ := Proofs.stationaryTransfer _ _ stochastic b other other_injective ι
  have h : ∫ m, cut.q - countReward arm b m (byRank b other m) ∂π.toMeasure ≤
      ∫ m, 3 * ‖proportions b m - cut.p‖ ∂π.toMeasure := by
    apply integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
    filter_upwards [H.onSet.ae] with m hm
    exact (other_reward hb (mem_countSet.mp hm)).trans (mul_le_mul_of_nonneg_left
      (short_le _) (by norm_num))
  rw [integral_sub (integrable_const _) (H.onSet.integrable _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at h
  rw [altLoss,hv,hb.alpha,relaxed,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (alt_mean hb H) (by norm_num))

theorem opt_le_alt (b : Budget) (ι : Initial 4 b) : arm.lossOpt b ι ≤ altLoss b ι :=
  sub_le_sub_left (Arm.upper_le_hard stochastic (priority other) ι) _

theorem opt_rates :
    TwoSided lattice Budget.t arm.lossOpt ∧ TwoSided lattice Budget.t altLoss := by
  obtain ⟨c,hc,h⟩ := optimum_lower
  have hu : 0 < 3 * altBound := mul_pos (by norm_num) altBound_pos
  exact ⟨⟨c,3*altBound,hc,hu,0,fun b _ hb ι => ⟨h _ hb _, (opt_le_alt b ι).trans (alt_upper hb ι)⟩⟩,
    ⟨c,3*altBound,hc,hu,0,fun b _ hb ι => ⟨(h _ hb _).trans (opt_le_alt b ι),alt_upper hb ι⟩⟩⟩

end LogArm
end Whittle
