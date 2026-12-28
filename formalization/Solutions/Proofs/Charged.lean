/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OnePath
public import Solutions.Proofs.Prices

/-! # The charged path criterion for all strategies and its stationary optimizers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Trajectory Support
namespace Support
variable {d : ℕ} {D : Arm d} {ν : ℝ} {π : OnePolicy d} {x : State d} {ρ : Measure (OnePath d)}

def stage (D : Arm d) (ν : ℝ) (ρ : Measure (OnePath d)) (n : ℕ) :=
  ∫ ω, D.r (ω n).2 (ω n).1 - ν * bit (ω n).2 ∂ρ

def atOne (ρ : Measure (OnePath d)) (v : V d) (n : ℕ) :=
  eval ρ n (fun _ i => v i)

theorem OneLaw.step_bound (H : OneLaw D π x ρ) (hD : D.Stochastic)
    {z : ℝ × V d} (hz : D.Bellman ν z) (n : ℕ) :
    stage D ν ρ n + atOne ρ z.2 (n+1) ≤ z.1 + atOne ρ z.2 n := by
  have h := (Arm.one_iff hD π x ρ).mp H
  have := h.prob
  unfold stage atOne
  rw [h.action n (fun _ u => D.r u.2 u.1 - ν * bit u.2),h.step,← eval_add]
  conv_rhs => lhs; rw [← h.const n z.1]
  rw [← eval_add]
  refine h.mono n fun l i => ?_
  unfold update
  rw [← sum_add_distrib]
  simp_rw [← mul_add]
  exact pmf_le _ fun a _ => hz.bound i a

theorem OneLaw.sum_bound (H : OneLaw D π x ρ) (hD : D.Stochastic)
    {z : ℝ × V d} (hz : D.Bellman ν z) (n : ℕ) :
    ∑ k ∈ range n, stage D ν ρ k ≤ n * z.1 + (‖z.2.ofLp‖ + ‖z.2.ofLp‖) := by
  have h := (Arm.one_iff hD π x ρ).mp H
  have hb (k) : -‖z.2.ofLp‖ ≤ atOne ρ z.2 k ∧ atOne ρ z.2 k ≤ ‖z.2.ofLp‖ :=
    abs_le.mp (h.abs_obs k _)
  have he (k) : stage D ν ρ k ≤ z.1 + (atOne ρ z.2 k - atOne ρ z.2 (k+1)) := by
    linarith [H.step_bound hD hz k]
  refine (sum_le_sum (s := range n) fun k _ => he k).trans ?_
  rw [sum_add_distrib,sum_range_sub' (atOne ρ z.2),sum_const,card_range,nsmul_eq_mul]
  linarith [(hb n).1,(hb 0).2]

theorem OneLaw.lower (H : OneLaw D π x ρ) (hD : D.Stochastic) (ν : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (oneAverage D ν ρ) := by
  let r := fun u : State d × Bool => D.r u.2 u.1 - ν * bit u.2
  have h := (Arm.one_iff hD π x ρ).mp H
  have hb (n) : -‖r‖ ≤ stage D ν ρ n := by
    refine (h.const n (-‖r‖)).symm.trans_le ?_
    refine le_trans ?_ (h.action n (fun _ u => r u)).symm.le
    exact h.mono n fun l i => le_pmf _ fun a _ =>
      (abs_le.mp (show |r (i,a)| ≤ ‖r‖ by simpa using norm_le_pi_norm r (i,a))).1
  apply isBoundedUnder_of_eventually_ge (a := -‖r‖)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [oneAverage,le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
  simpa only [stage,sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range n) fun k _ => hb k

theorem OneLaw.upper (H : OneLaw D π x ρ) (hD : D.Stochastic)
    {z : ℝ × V d} (hz : D.Bellman ν z) :
    limsup (oneAverage D ν ρ) atTop ≤ z.1 := by
  have he : Tendsto (fun n : ℕ => z.1 + (‖z.2.ofLp‖ + ‖z.2.ofLp‖) / n) atTop
      (𝓝 z.1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ‖z.2.ofLp‖ + ‖z.2.ofLp‖)
      |>.div_atTop tendsto_natCast_atTop_atTop).const_add z.1
  refine le_trans (limsup_le_limsup ?_ (H.lower hD ν).isCoboundedUnder_le
    he.isBoundedUnder_le) he.limsup_eq.le
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (div_le_div_of_nonneg_right (H.sum_bound hD hz n) (Nat.cast_nonneg _)).trans_eq ?_
  rw [add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable {f : Rule d}

theorem OneLaw.rule_state (H : OneLaw D (fun _ i => PMF.pure (f i)) x ρ)
    (hD : D.Stochastic) (n : ℕ) (v : State d → ℝ) :
    eval ρ n (fun _ i => v i) = ((Arm.single hD f).T ^ n) v x := by
  have h := (Arm.one_iff hD _ x ρ).mp H
  induction n generalizing v with
  | zero => rw [h.initial,pmf_pure]; simp
  | succ n ih =>
    rw [h.step,pow_succ,mul_apply_eq_comp, ← ih]
    apply congrArg (eval ρ n)
    funext l i
    exact pmf_pure (f i) (fun a => ∑ y, D.P a i y * v y)

theorem OneLaw.rule_average (H : OneLaw D (fun _ i => PMF.pure (f i)) x ρ)
    (hD : D.Stochastic) {z : ℝ × V d} (hz : ruleEquation D ν f z) :
    Tendsto (oneAverage D ν ρ) atTop (𝓝 z.1) := by
  let Q := Arm.single hD f
  have he : oneAverage D ν ρ = Q.avg (D.net ν f) x := by
    funext n
    refine congrArg (· / (n:ℝ)) (sum_congr rfl fun k _ => ?_)
    refine ((Arm.one_iff hD _ x ρ).mp H).action k
      (fun _ u => D.r u.2 u.1 - ν * bit u.2) |>.trans ?_
    simp only [pmf_pure]
    exact H.rule_state hD k (D.net ν f)
  rw [he]
  apply Q.avg_limit (Q.const z.1) (h := z.2.ofLp)
  ext i
  have hh := hz.2 i
  rw [Arm.charged_single hD ν f] at hh
  change D.net ν f i = z.1 + (z.2 i - (Arm.single hD f).T z.2.ofLp i)
  linarith

end Support

theorem Proofs.chargedGain : ChargedGainGoal := by
  intro d D hD hR ν
  have hz := Arm.gh_bellman hD hR ν
  refine ⟨fun π x => ⟨Arm.one_law hD π x,fun ρ h => h.upper hD hz⟩,fun f => ?_⟩
  rw [Arm.optimalRule_iff hD hR]
  refine ⟨fun he _ _ h => h.rule_average hD he,fun h => ?_⟩
  let x : State d := ⟨0,hD.1⟩
  let : Nonempty (State d) := ⟨x⟩
  obtain ⟨z,he,_⟩ := Arm.rule_pair hD hR ν f
  obtain ⟨ρ,hρ,_⟩ := Arm.one_law hD (fun _ i => PMF.pure (f i)) x
  obtain ⟨p,hp⟩ := (Arm.single hD f).stationary
  exact (hz.attains hD hR hp).mp ((Arm.rule_gain hD hp he).trans
    (tendsto_nhds_unique (hρ.rule_average hD he) (h _ _ hρ)))

end Whittle
