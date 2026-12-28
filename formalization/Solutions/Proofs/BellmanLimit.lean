/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HorizonLimit

/-! # Passage through Gaussian expectations and attained Bellman minima -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Metric
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y u : V d} {ν β θ K : ℝ}
    {g f : V d → ℝ} {G F : ℕ → V d → ℝ} {t : ℕ → ℝ}

theorem ValueLip.moving (hg : ∀ n, ValueLip (G n) K)
    {y : ℕ → V d} (hy : Tendsto y atTop (𝓝 x)) {v : ℝ}
    (he : Tendsto (fun n => G n x) atTop (𝓝 v)) :
    Tendsto (fun n => G n (y n)) atTop (𝓝 v) := by
  have ht : Tendsto (fun n => K*‖y n-x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using (hy.sub_const x).norm.const_mul K
  have hd : Tendsto (fun n => G n (y n)-G n x) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => abs_nonneg _) (fun n => (hg n).bound _ _)
  simpa only [sub_add_cancel,zero_add] using hd.add he

theorem ValueLip.smooth_limit (h : C.Singular D) (hD : D.Stochastic)
    (hg : ∀ n, ValueLip (G n) K)
    (he : ∀ y ∈ tangent d, Tendsto (fun n => G n y) atTop (𝓝 (g y)))
    (hx : x ∈ tangent d) {y : ℕ → V d} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => C.smooth D (G n) (y n)) atTop (𝓝 (C.smooth D g x)) := by
  obtain ⟨M,hM⟩ := (ValueLip.moving hg hy (he _ hx)).abs.bddAbove_range
  unfold Cut.smooth
  apply tendsto_integral_of_dominated_convergence (fun z => K*‖z‖ + M)
    (fun n => ((hg n).shift C D _).aestronglyMeasurable)
    (((C.noise_int D).const_mul _).add (integrable_const _))
  · intro n
    filter_upwards with z
    have hz := (hg n).bound (y n+z) (y n)
    rw [add_sub_cancel_left] at hz
    have hb : |G n (y n)| ≤ M := hM (Set.mem_range_self n)
    have ha := abs_add_le (G n (y n+z)-G n (y n)) (G n (y n))
    rw [sub_add_cancel] at ha
    exact (Real.norm_eq_abs _).trans_le (ha.trans (add_le_add hz hb))
  · filter_upwards [(h.centered hD).2.1] with z hz
    exact ValueLip.moving hg (hy.add_const z) (he _ ((tangent d).add_mem hx hz))

namespace Cut

theorem bell_limit (h : C.Singular D) (hD : D.Stochastic)
    (hg : ∀ n, ValueLip (G n) K)
    (he : ∀ y ∈ tangent d, Tendsto (fun n => G n y) atTop (𝓝 (g y)))
    (ht : Tendsto t atTop (𝓝 θ)) (hx : x ∈ tangent d) (ν : ℝ)
    {v : ℕ → V d} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => C.bell D ν (t n) (G n) x (v n)) atTop (𝓝 (C.bell D ν θ g x u)) := by
  have hd : Tendsto (fun n => C.drift D x (v n)) atTop (𝓝 (C.drift D x u)) :=
    tendsto_const_nhds.add (((C.B D).continuous_of_finiteDimensional.tendsto _).comp hv)
  exact (((dot_continuous _).tendsto _).comp hv).add
    (ht.mul (ValueLip.smooth_limit h hD hg he (C.drift_mem hD hx u) hd))

theorem Equation.limit (h : C.Singular D) (hD : D.Stochastic)
    (hg : ∀ n, ValueLip (G n) K)
    (he : ∀ y ∈ tangent d, Tendsto (fun n => G n y) atTop (𝓝 (g y)))
    (ht : Tendsto t atTop (𝓝 θ)) (hf : ∀ y ∈ tangent d, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (H : ∀ n, C.Equation D ν β (t n) (G n) (F n))
    (hb : ∀ x ∈ tangent d, ∃ M : ℝ, ∀ n : ℕ, ∀ u ∈ C.actions β x,
      C.bell D ν (t n) (G n) x u = F n x → ‖u‖ ≤ M) :
    C.Equation D ν β θ g f := by
  intro x hx
  constructor
  · choose v hv hv' using fun n => (H n).attained hx
    obtain ⟨M,hm⟩ := hb x hx
    have hc := (isCompact_closedBall (0 : V d) M).inter_left (C.actions_closed β x)
    obtain ⟨u,hu,φ,hφ,ht'⟩ := hc.tendsto_subseq (x := v) (fun n =>
      ⟨hv n,by rw [mem_closedBall,dist_zero_right]; exact hm n _ (hv n) (hv' n)⟩)
    have hh := bell_limit h hD (fun n => hg (φ n))
      (fun y hy => (he y hy).comp hφ.tendsto_atTop)
      (ht.comp hφ.tendsto_atTop) hx ν ht'
    exact ⟨u,hu.1,tendsto_nhds_unique_of_eventuallyEq hh ((hf _ hx).comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => hv' (φ n))⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact le_of_tendsto_of_tendsto' (hf _ hx)
      (bell_limit h hD hg he ht hx ν (tendsto_const_nhds (x := u)))
      (fun n => (H n).le hx hu)

theorem TrackingData.fixed (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    C.Equation D ν β θ (C.infiniteCost D ν β θ) (C.infiniteCost D ν β θ) := by
  have he := T.limit h hS hs hθ β
  have H := T.regular h hS hs hθ
  apply Equation.limit (F := fun n => C.horizon D ν θ (n+1) β) h hS.1
    (fun n => (H n).lip β) (fun y _ => he y) tendsto_const_nhds
    (fun x _ => (he x).comp (tendsto_add_atTop_nat 1))
    (fun n => T.equation h hS hs hθ n β)
  intro x hx
  obtain ⟨a,ha,hh⟩ := hs.coercive
  obtain ⟨M,hM⟩ := T.bounded h hS hs hθ β x
  refine ⟨M/a,?_⟩
  intro n u hu hu'
  rw [le_div_iff₀ ha,mul_comm]
  exact ((hh _ _ _ hu).1.trans (hh _ _ _ hu).2).trans
    ((bell_lower h hS.1 hθ.1.le (fun y _ => (H n).nonneg β y) hx ν u).trans
      (hu'.trans_le (hM (Set.mem_range_self (n+1)))))

end Cut
end Whittle
