/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnError
public import Solutions.Proofs.FaceResidual

/-! # Uniform near and far rounding estimates on bounded quota windows -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K M r R J : ℝ}
    {g L : V d → ℝ} {x u : V d}

theorem Budget.small_t (hr : 0 < r) :
    ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → b.t ≤ r := by
  have ht : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hr))
  exact ⟨n,fun _ h => (hn _ h).le⟩

namespace Cut

theorem StableControl.minimizer (H : C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β) L M r)
    (hx : x ∈ tangent d) (hu : u ∈ C.minimizers D ν β x) :
    L (C.drift D x u) ≤ r * L x + M ∧ ‖u‖ ≤ M*(1+‖x‖) := by
  have he := H.step x hx u hu.1 0 le_rfl (by rw [(mem_minimizers.mp hu).2,add_zero])
  simp only [add_zero] at he
  exact ⟨he.1,(norm_le_l1 _).trans he.2⟩

theorem TrackingData.face_residual (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β, ∀ x ∈ tangent d, ∀ u ∈ C.minimizers D ν β x,
      ∀ w ∈ C.actions β x, (∀ i, u i = 0 → w i = 0) → C.Rank D →
      C.residual D ν β x w ≤ K*‖w-u‖^2 := by
  by_cases hr : C.Rank D
  · obtain ⟨K,hK,hk⟩ := hr.residual h hS.1 T.K
    exact ⟨K,hK,fun β x hx u hu w hw hz _ => hk ν β (T.optimal h hS hs β) x hx u hu w hw hz⟩
  · exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ he => (hr he).elim⟩

end Cut

theorem Proofs.integerRounding : IntegerRoundingGoal := by
  intro d D C ν hS h hs R hR
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨K,hK,hk⟩ := T.face_residual h hS hs
  obtain ⟨B,hB,hb⟩ := linear_bound (C.B D)
  obtain ⟨a,v,L,r,_,hL,_,_,he⟩ := T.drift h hS hs hR
  obtain ⟨s,hs,hu⟩ := h.near_capacity hS L hL
  obtain ⟨n,hn⟩ := Budget.small_t hs
  let M := 1+B*d+K*d^2
  have hp : 0 < M := by unfold M; positivity
  refine ⟨M,s,hp,hs,n,?_⟩
  intro b ht hw m hm x β
  have hx := h.X_mem hm
  have ht' := b.t_pos
  refine ⟨h.far_exists hS hm,?_,?_⟩
  · intro l hl
    exact (hl.drift h hS hb hB).trans (mul_le_mul_of_nonneg_right
      (by unfold M; linarith [show 0 ≤ K*(d:ℝ)^2 by positivity]) (by positivity))
  intro hx' u hw'
  have hc := ((he β hw).minimizer hx hw').2
  refine ⟨h.near_exists hm hw'.1 (hu _ (hn _ ht) m hx' u hc),?_⟩
  intro l hl
  refine ⟨hl.approx hw'.1,fun hr => ?_⟩
  refine (hk β x hx u hw' _ (h.U_mem hl.1) (fun i => (hl.approx hw'.1 i).2) hr).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hl.norm hw'.1) 2) hK).trans ?_)
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold M; linarith [show 0 ≤ B*(d:ℝ) by positivity])
    (sq_nonneg _)

end Whittle
