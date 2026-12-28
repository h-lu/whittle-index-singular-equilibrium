/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitOccupation

/-! # Exponential and small first-moment components for all optimal count occupations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {ρ : PMF (Pair d)}
    {ν M r c A P B Q : ℝ} {L : V d → ℝ}

namespace TailSplit
theorem decompose (H : BranchData C D ν .optimum)
    (S : C.StableControl D ν (b.beta C.q) (C.JOpt D ν (b.beta C.q))
      (C.v D ν (b.beta C.q)) L M r) (hρ : D.StationaryOccupation b ρ)
    (hA : (∫ z, C.scaledResidual D ν b z ∂ρ.toMeasure) ≤ A*b.t)
    (hB : (∫ z, value c b.t (L (C.X b z.1)) ∂ρ.toMeasure) ≤ B)
    (hP : P = (1+M)*M) (hQ : B ≤ Q) (hQ' : P*B+M*A ≤ Q) :
    Decomposition C b ρ (c/P^2) Q := by
  have hM := S.pos
  have hp : 0 < P := by rw [hP]; positivity
  let w := fun z : Pair d => L (C.X b z.1)
  let f := fun z => P*core c b.t (w z)
  let g := fun z => P*rest c b.t (w z) + M*C.scaledResidual D ν b z
  have hw : ∀ᵐ z ∂ρ.toMeasure, 0 ≤ w z :=
    hρ.feasible.mono fun _ hf => (S.positive (H.2.1.X_mem hf.1)).le
  refine push C hρ f g ?_ ?_ ?_
  · filter_upwards [hρ.feasible,hw] with z hf hz
    have ha : 0 ≤ C.scaledResidual D ν b z := H.residual_nn (H.2.1.X_mem hf.1) (H.2.1.U_mem hf)
    have hv := (S.action_step (H.2.1.X_mem hf.1) (H.2.1.U_mem hf) ha).2
    refine ⟨mul_nonneg hp.le (core_nn _ _ hz),
      add_nonneg (mul_nonneg hp.le (rest_nn _ _ hz)) (mul_nonneg hM.le ha),hv.trans_eq ?_⟩
    unfold f g rest w Cut.scaledResidual
    rw [hP]
    ring
  · refine le_trans (integral_mono_ae (hρ.onSet.integrable _)
      (hρ.onSet.integrable _) ?_) (hB.trans hQ)
    filter_upwards [hw] with z hz
    unfold f
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
    exact exp_le c b.t_pos hz
  have he : (∫ z, rest c b.t (w z) ∂ρ.toMeasure) ≤ b.t*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB b.t_pos.le)
    rw [← integral_const_mul]
    exact integral_mono (hρ.onSet.integrable _) (hρ.onSet.integrable _)
      (fun z => rest_le _ _ b.t_pos)
  unfold g
  rw [integral_add (hρ.onSet.integrable _) (hρ.onSet.integrable _),
    integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left he hp.le)
    (mul_le_mul_of_nonneg_left hA hM.le)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hQ' b.t_pos.le)

end TailSplit

theorem Proofs.optimalTails : OptimalTailsGoal := by
  intro d D C ν H R hR
  obtain ⟨A,hA,n,ha⟩ := H.optimal_residual hR
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  obtain ⟨_,_,M,r,_,hM,hr,hr',hs⟩ := T.drift H.2.1 H.1 H.2.2.2 hR
  obtain ⟨c,hc,hn⟩ := TailSplit.noise (rate_pos H.1.1.1) hM hr.le hr'
  let P := (1+M)*M
  let B := TailSplit.coefficient d r A
  let Q := max A (max B (P*B+M*A))
  have hp : 0 < P := by unfold P; positivity
  have hQ : A ≤ Q := le_max_left _ _
  refine ⟨c/P^2,Q,by positivity,hA.trans_le hQ,n,?_⟩
  intro b hb hw law hl ho
  have ht := ha b hb hw law hl ho
  have S := hs _ hw
  have hu := TailSplit.stationary H S hl ht hn
  exact ⟨ht.trans (mul_le_mul_of_nonneg_right hQ b.t_pos.le),
    TailSplit.decompose H S hl ht hu rfl ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end Whittle
