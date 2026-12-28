/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PoissonDecay

/-! # Continuity, summability and projection of the Poisson solution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R M r : ℝ} {x : V d}

theorem Decays.geo (hd : C.Decays D ν R M r) (a : ℝ) :
    Summable fun n : ℕ => M*r^n*a :=
  ((summable_geometric_of_lt_one hd.2.1.le hd.2.2.1).mul_left M).mul_right a

theorem Decays.series (hd : C.Decays D ν R M r) (hb : |β| ≤ R) (hx : x ∈ tangent d) :
    Summable (C.wSeries D ν β x) := by
  exact (hd.geo (1 + ‖x‖)).of_norm_bounded (fun n =>
    (Real.norm_eq_abs _).trans_le (hd.2.2.2 β hb x hx n))

theorem Decays.growth (hd : C.Decays D ν R M r) (hb : |β| ≤ R) (hx : x ∈ tangent d) :
    |C.hW D ν β x| ≤ M*(1-r)⁻¹*(1 + ‖x‖) := by
  rw [← Real.norm_eq_abs,hW]
  have hs := (hd.series hb hx).norm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun n =>
    (Real.norm_eq_abs _).trans_le (hd.2.2.2 β hb x hx n)) (hd.geo _)).trans_eq ?_)
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hd.2.1.le hd.2.2.1]

theorem Singular.hW_proj (h : C.Singular D) (hD : D.Stochastic) (ν β : ℝ) :
    C.Factors D (C.hW D ν β) := by
  intro x hx
  unfold hW
  refine tsum_congr fun n => ?_
  exact congrArg (· - C.JW D ν β) (h.reward_proj hD ν β n x hx)

theorem Decays.JW_cont (hd : C.Decays D ν R M r) :
    ContinuousOn (C.JW D ν) {β | |β| ≤ R} := by
  have ht : TendstoUniformlyOn (fun n β => C.rewardIter D ν n β 0) (C.JW D ν) atTop
      {β | |β| ≤ R} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one hd.2.1.le hd.2.2.1).const_mul M
    rw [mul_zero] at hv
    filter_upwards [hv.eventually (gt_mem_nhds hε)] with n hn β hb
    rw [dist_comm,Real.dist_eq]
    have he := hd.2.2.2 β hb 0 (Submodule.zero_mem _) n
    rw [norm_zero,add_zero,mul_one] at he
    exact he.trans_lt hn
  apply ht.continuousOn
  refine (Eventually.of_forall fun n => ?_).frequently
  obtain ⟨K,hk⟩ := C.reward_lip D ν n
  exact (hk.cont.comp (show Continuous (fun β : ℝ => (β,(0 : V d))) by fun_prop)).continuousOn

set_option maxHeartbeats 580000 in
theorem Singular.hW_cont (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hr : C.Rank D) (ν : ℝ) :
    Continuous (fun z : ℝ × V d => C.hW D ν z.1 (C.proj D z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := ‖z‖ + 1
  have hR : 0 < R := by unfold R; positivity
  let S := Metric.ball (0 : ℝ × V d) R
  have hs : S ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by
    simp only [Metric.mem_ball,dist_zero_right,R]; linarith)
  obtain ⟨M,r,hd⟩ := h.series_decay hS hu hr hR ν
  have hb (a : ℝ × V d) (ha : a ∈ S) : ‖a‖ ≤ R := by
    simpa only [Metric.mem_ball,dist_zero_right] using (Metric.mem_ball.mp ha).le
  have hm : Set.MapsTo Prod.fst S {β : ℝ | |β| ≤ R} := fun a ha =>
    (Real.norm_eq_abs a.1).symm.trans_le ((norm_fst_le a).trans (hb a ha))
  refine ContinuousOn.continuousAt ?_ hs
  unfold hW
  refine continuousOn_tsum (f := fun n (a : ℝ × V d) => C.wSeries D ν a.1 (C.proj D a.2) n)
    ?_ (hd.geo (1+R)) ?_
  swap
  · intro n a ha
    rw [Real.norm_eq_abs]
    have hp := hd.1
    have hr' := hd.2.1
    exact (hd.2.2.2 a.1 (hm ha) _ (C.proj_tangent D _) n).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right
        ((C.norm_proj D _).trans ((norm_snd_le a).trans (hb a ha))) _) (by positivity))
  · intro n
    obtain ⟨K,hk⟩ := C.reward_lip D ν n
    have hc := hk.cont.comp (show Continuous (fun a : ℝ × V d => (a.1,C.proj D a.2)) by
      fun_prop)
    exact hc.continuousOn.sub (hd.JW_cont.comp continuous_fst.continuousOn hm)

end Cut
end Whittle
