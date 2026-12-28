/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DecisionMoment

/-! # Exact conversion of return starts to ordinary-time occupancy and its exponential bound -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {r M c : ℝ} {h : ℕ} {ρ : TimedLaw d} {T : Table d} {L : V d → ℝ}

namespace Timed

def returning (C : Cut d) (b : Budget) (r : ℝ) : Set (Obs d) :=
  {z | ¬near C b r z.1 z.2}

def start (C : Cut d) (b : Budget) (r : ℝ) : Set (Obs d) :=
  {z | z.1 = 0 ∧ r/b.t < ‖C.X b z.2‖}

theorem timer_identity (C : Cut d) (b : Budget) (r : ℝ) (hh : 0 < h) (z : Obs d) :
    (returning C b r).indicator (fun _ => (1:ℝ)) z =
      (start C b r).indicator (fun _ => (h:ℝ)) z +
        ((z.1:ℝ) - (after C b r h z.1 z.2:ℝ)) := by
  rcases z with ⟨k,m⟩
  by_cases hk : k = 0
  · subst k
    by_cases hm : ‖C.X b m‖ ≤ r/b.t
    · simp [returning,near,start,after,not_lt.mpr hm]
    · simp [returning,near,start,after,not_le.mp hm,Nat.cast_sub hh]
  · have hk' := Nat.pos_of_ne_zero hk
    simp [returning,near,start,hk,after,hk',Nat.cast_sub hk']

end Timed

namespace Support.TimedInvariant
variable (H : TimedInvariant C D b r h T ρ)
include H

theorem frequency (hD : D.Stochastic) (hh : 0 < h) (hv : ValidTable C b σ r h T) :
    ρ.toMeasure.real (returning C b r) = ρ.toMeasure.real (start C b r)*h := by
  have he := congrArg (fun f : Obs d → ℝ => ∫ z, f z ∂ρ.toMeasure)
    (funext (timer_identity C b r hh))
  rw [integral_add (H.onSet.integrable _) (H.onSet.integrable _),
    integral_sub (H.onSet.integrable _) (H.onSet.integrable _),
    H.timer_balance hD hv (fun k => (k:ℝ)),sub_self,add_zero,
    integral_indicator_const _ (Set.to_countable _).measurableSet,
    integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul,smul_eq_mul,mul_one] at he
  exact he

theorem rare (hD : D.Stochastic) (hh : 0 < h) (hv : ValidTable C b σ r h T)
    (hr : 0 < r) (hc : 0 < c) (hM : 0 < M)
    (hl : ∀ x ∈ tangent d, (1+‖x‖)/M ≤ L x) (hs : C.Singular D)
    (hi : ∫ z, decision (Epoch.weight C b L c) z ∂ρ.toMeasure ≤ M) :
    ρ.toMeasure.real (returning C b r) ≤ M*h*exp (-(c*(r/M)^2)*b.N) := by
  let a := c*(r/M)^2
  have hb : ∀ᵐ z ∂ρ.toMeasure, (start C b r).indicator (fun _ => exp (a*b.N)) z ≤
      decision (Epoch.weight C b L c) z := by
    filter_upwards [H.onSet.ae] with z hz
    by_cases ha : z ∈ start C b r
    · rw [Set.indicator_of_mem ha,decision,ite_eq_left ha.1,Epoch.weight,exp_le_exp]
      have ht : (r/M)*Real.sqrt b.N ≤ L (C.X b z.2) := by
        have hy := ha.2
        rw [Budget.t,div_inv_eq_mul] at hy
        rw [div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right (hy.le.trans (le_add_of_nonneg_left zero_le_one))
          hM.le).trans (hl _ (hs.X_mem (mem_carrier.mp hz).2))
      have he := pow_le_pow_left₀ (by positivity) ht 2
      rw [mul_pow,Real.sq_sqrt b.N_real.le] at he
      unfold a
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he hc.le
    · rw [Set.indicator_of_notMem ha,decision]
      split
      · exact (exp_pos _).le
      · exact le_rfl
  have he := (integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _) hb).trans hi
  rw [integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul] at he
  rw [H.frequency hD hh hv,neg_mul,Real.exp_neg,mul_right_comm M,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (exp_pos _)).mpr he) (Nat.cast_nonneg _)

end Support.TimedInvariant
end Whittle
