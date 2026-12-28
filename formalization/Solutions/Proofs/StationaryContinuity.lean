/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WindowTail
public import Solutions.Proofs.MomentLimit

/-! # Continuous dependence of the invariant Gaussian chain on the quota shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {P : ℕ → Measure (V d)} {μ : Measure (V d)}
  {z : ℕ → ℝ} {β : ℝ}

theorem WeakL.evolve (hw : WeakL P μ) (C : Cut d) (D : Arm d)
    (hz : Tendsto z atTop (𝓝 β)) :
    WeakL (fun i => evolveW C D (z i) (P i)) (evolveW C D β μ) := by
  let f := fun a : ℝ × V d × V d => C.f D a.1 a.2.1 + a.2.2
  have hc : Continuous f :=
    ((C.f_cont D).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
      (continuous_snd.comp continuous_snd)
  have he (γ : ℝ) (ν : Measure (V d)) :
      ((ν.prod (C.noise D)).map (Prod.mk γ)).map f = evolveW C D γ ν := by
    rw [Measure.map_map hc.measurable (show Measurable (fun t : V d × V d => (γ,t)) from by fun_prop)]
    rfl
  have ht := ((hw.prod (WeakL.const (C.noise D))).parameter hz).map hc
  simpa only [he] using ht

theorem WeakL.invariant (hw : WeakL P μ) (hz : Tendsto z atTop (𝓝 β))
    (hi : ∀ n, C.WInvariant D (z n) (P n)) : C.WInvariant D β μ := by
  refine ⟨hw.1,hw.carried (fun i => (hi i).2.1),?_⟩
  have he : (fun i => evolveW C D (z i) (P i)) = P := funext fun i => (hi i).2.2
  have ht := hw.evolve C D hz
  rw [he] at ht
  exact ht.unique hw

theorem bound_sequence (hz : Tendsto z atTop (𝓝 β)) :
    ∃ R : ℝ, 0 < R ∧ |β| ≤ R ∧ ∀ n, |z n| ≤ R := by
  obtain ⟨M,hM⟩ := hz.abs.bddAbove_range
  exact ⟨max (1+|β|) M,lt_of_lt_of_le (by positivity) (le_max_left _ _),
    (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _),
    fun i => (hM (Set.mem_range_self i)).trans (le_max_right _ _)⟩

theorem Cut.Singular.mu_cont (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hz : Tendsto z atTop (𝓝 β)) :
    LawLimit (C.mu D ∘ z) (C.mu D β) := by
  obtain ⟨R,_,_,hR⟩ := bound_sequence hz
  obtain ⟨c,M,hc,hM,ht⟩ := h.stationary_square hS hu R
  have hi := h.stationary hS hu β
  refine weak_identify (fun i => (ht (z i) (hR i)).1.1) hi.1 hc hM.le
    (fun i => (ht (z i) (hR i)).2) ?_
  intro φ hφ ν hw
  exact h.invariant_unique hS hu (hw.invariant (hz.comp hφ)
    (fun i => h.stationary hS hu (z (φ i)))) hi

theorem Proofs.lawContinuity : LawContinuityGoal := by
  intro d D C hS h hu
  exact ⟨fun _ _ => h.mu_cont hS hu,fun _ => h.window_tail hS hu⟩

end Whittle
