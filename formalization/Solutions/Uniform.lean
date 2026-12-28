/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Counts
public import Solutions.Proofs.Attraction
public import Solutions.Proofs.ExponentialLoss

/-! # Theorem 2.4 • uniform attraction, invariant tails and loss -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- Theorem 2.4, p. 7. The same two constants precede all integer budgets,
all invariant laws, all radii and all initial laws. The geometric conclusion
is included explicitly to distinguish (2.5) from pointwise attraction. -/
theorem theorem_2_4 :
  ∀ (d : ℕ) (D : Arm d) (q : ℝ) (p : V d),
    D.Standard → D.Fixed q p → D.Uniform q p →
    D.Halving q p ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ b : Budget,
      (∃ π, D.StationaryW b π) ∧
      (∀ π, D.StationaryW b π → ∀ u : ℝ, 0 ≤ u →
        π.toMeasure.real {m | ‖proportions b m - p‖ > C * |b.alpha - q| + u} ≤
          C * Real.exp (-c * b.N * u^2)) ∧
      ∀ ι : Initial d b,
        0 ≤ D.gain b ι ∧ D.gain b ι ≤ D.lossW b ι ∧
        D.lossW b ι ≤ C * (b.t + |b.alpha - q|) ∧
        (b.alpha = q →
          (Regular q p ∨ ∃ j l : State d, l.val = j.val + 1 ∧ atCut q p j ∧
            D.index j = D.index l) →
          D.lossW b ι ≤ C * Real.exp (-c * b.N)) := by
  intro d D q p hS hf hu
  have hh := hu.halving hS.1 hf
  obtain ⟨c,C,h⟩ := Concentration.shift_bound hS.1 hh
  obtain ⟨L,hL,h₁⟩ := Arm.loss_bound hS hf h
  obtain ⟨a,A,ha,hA,h₂⟩ := Arm.exponential_bound hS hf h
  let B := C+L+A
  have hC := h.2.1
  have hb : C ≤ B := by unfold B; linarith
  have hl : L ≤ B := by unfold B; linarith
  have he : A ≤ B := by unfold B; linarith
  refine ⟨hh,min c a,B,lt_min h.1 ha,hC.trans_le hb,fun b => ?_⟩
  refine ⟨Arm.invariant_exists hS.1 b Fin.val_injective,fun π H u hu => ?_,fun ι => ?_⟩
  · have hm : {m | ‖proportions b m-p‖ > B*|b.alpha-q| + u} ⊆
        {m | ‖proportions b m-p‖ > C*|b.alpha-q| + u} :=
      fun _ hm => lt_of_le_of_lt (add_le_add_left
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) _) hm
    refine (measureReal_mono hm).trans ((h.tail H u hu).trans ?_)
    exact mul_le_mul hb (Real.exp_le_exp.mpr (by gcongr; exact min_le_left _ _))
      (Real.exp_pos _).le (hC.trans_le hb).le
  · obtain ⟨h₃,h₄⟩ := Arm.w_loss_nonneg hS.1 ι
    refine ⟨h₃,h₄,(h₁ b ι).trans (mul_le_mul_of_nonneg_right hl
      (add_nonneg b.t_pos.le (abs_nonneg _))),fun hq hr => ?_⟩
    refine (h₂ b ι hq hr).trans ?_
    exact mul_le_mul he (Real.exp_le_exp.mpr (by gcongr; exact min_le_right _ _))
      (Real.exp_pos _).le (hC.trans_le hb).le

end Whittle
