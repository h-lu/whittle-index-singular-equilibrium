/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Tail
public import Solutions.Proofs.Relaxation
public import Solutions.Proofs.FixedPoint

/-! # From invariant means to a uniform bound for every initial law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
variable {d : ℕ} {D : Arm d} {b : Budget} {π : CountLaw d} {p : V d} {q c C : ℝ}

namespace Arm

theorem w_transfer (hD : D.Stochastic) (ι : Initial d b) :
    ∃ π, D.StationaryW b π ∧ D.wValue b ι =
      ∫ m, countReward D b m (wCounts b m) ∂π.toMeasure :=
  Proofs.stationaryTransfer d D hD b Fin.val Fin.val_injective ι

theorem w_loss_nonneg (hD : D.Stochastic) (ι : Initial d b) :
    0 ≤ D.gain b ι ∧ D.gain b ι ≤ D.lossW b ι := by
  obtain ⟨h₁,h₂,h₃⟩ := gap_bounds hD b ι
  exact ⟨h₂,by linarith⟩

theorem loss_bound (hS : D.Standard) (hf : D.Fixed q p) (h : ShiftBound D q p c C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (b : Budget) (ι : Initial d b),
      D.lossW b ι ≤ A * (b.t + |b.alpha-q|) := by
  obtain ⟨L,hL⟩ := D.lip
  obtain ⟨K,hK,h₀⟩ := relaxed_lipschitz hS.1 hS.2.1
  have hc := h.1
  have hC := h.2.1
  have hl := hL.1
  let J := K+L+L*C
  let T := L*(1+1/c)*C
  have hJ : 0 < J := by unfold J; positivity
  have hT : 0 < T := by unfold T; positivity
  refine ⟨J+T,add_pos hJ hT,fun b ι => ?_⟩
  obtain ⟨π,H,he⟩ := w_transfer hS.1 ι
  let a := |b.alpha-q|
  let f := fun m => countReward D b m (wCounts b m)
  let g := fun m => ‖proportions b m - p‖
  have hp (m) (hm : ValidCounts b m) :
      D.relaxed b.alpha - f m ≤ (K+L)*a + L*g m := by
    have hh := (abs_le.mp (h₀ _ ⟨b.alpha_pos.le,b.alpha_lt.le⟩ _
      ⟨hf.1.le,hf.2.1.le⟩)).2
    have hr := (abs_le.mp (hL.reward b.alpha q (proportions b m) p)).1
    rw [hf.reward hS,count_reward_eq D hm] at hr
    unfold f a g
    linarith
  have hi : ∫ m, D.relaxed b.alpha - f m ∂π.toMeasure ≤
      ∫ m, (K+L)*a + L*g m ∂π.toMeasure := by
    refine integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _) ?_
    exact H.onSet.ae.mono fun _ hm => hp _ (mem_countSet.mp hm)
  rw [integral_sub (integrable_const _) (H.onSet.integrable _),
    integral_add (integrable_const _) (H.onSet.integrable _),integral_const_mul L g,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at hi
  rw [lossW,he]
  refine hi.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (h.mean H) hl.le) _).trans ?_)
  change (K+L)*a + L*(C*a + b.t*(1+1/c)*C) ≤ (J+T)*(b.t+a)
  have he' : (K+L)*a + L*(C*a + b.t*(1+1/c)*C) = J*a+T*b.t := by unfold J T; ring
  rw [he']
  linarith [mul_nonneg hJ.le b.t_pos.le,mul_nonneg hT.le (show 0 ≤ a from abs_nonneg _)]

end Arm
end Whittle
