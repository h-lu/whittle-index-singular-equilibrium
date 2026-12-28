/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TrackingPrice

/-! # Convex finite-horizon recursions with a common tracking estimate -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y u v : V d} {ν β γ θ δ : ℝ}

theorem Singular.track_drift (h : C.Singular D) (x y u : V d) (δ : ℝ) :
    C.drift D x (u+C.returnChanges (x-y)+C.w δ 0) - C.drift D y u =
      C.returnDrift D (x-y) + C.B D (C.w δ 0) := by
  rw [← h.return_eq]
  simp only [drift,map_add,map_sub]
  abel

def horizon (C : Cut d) (D : Arm d) (ν θ : ℝ) : ℕ → ℝ → V d → ℝ
  | 0 => fun _ _ => 0
  | n+1 => fun β => C.update D ν β θ (horizon C D ν θ n β)

namespace TrackingData
variable {T : C.TrackingData D ν} {F U : ℝ → V d → ℝ}

structure Regular (T : C.TrackingData D ν) (θ : ℝ) (F : ℝ → V d → ℝ) : Prop where
  factor : ∀ β x, F β x = F β (C.proj D x)
  nonneg : ∀ β x, 0 ≤ F β x
  convex : ∀ β, ConvexOn ℝ (tangent d : Set (V d)) (F β)
  compare : T.Compares θ F

theorem Regular.lip (H : T.Regular θ F) (β : ℝ) : ValueLip (F β) T.K :=
  T.value_lip H.compare H.factor β

theorem Regular.compare_next (H : T.Regular θ F) (h : C.Singular D) (hS : D.Standard)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (he : ∀ β, C.Equation D ν β θ (F β) (U β)) :
    T.Compares θ U := by
  intro β γ x hx y hy
  obtain ⟨u,hu,hb⟩ := (he γ).attained hy
  let v := u + C.returnChanges (x-y) + C.w (β-γ) 0
  have hd := (tangent d).sub_mem hx hy
  have hv : v ∈ C.actions β x := by
    simpa only [add_sub_cancel] using h.track hS hd (β-γ) hu
  have ht := (he β).le hx hv
  have hg : C.smooth D (F β) (C.drift D x v) ≤ C.smooth D (F γ) (C.drift D y u) +
      T.charge θ (β-γ) (C.returnDrift D (x-y) + C.B D (C.w (β-γ) 0)) := by
    apply (H.lip β).smooth_shift (H.lip γ) h hS.1
    intro z hz
    have hz' := H.compare β γ _ ((tangent d).add_mem (C.drift_mem hS.1 hx v) hz)
      _ ((tangent d).add_mem (C.drift_mem hS.1 hy u) hz)
    rw [add_sub_add_right_eq_sub,h.track_drift] at hz'
    exact hz'
  have hs := T.step h hS.1 hθ hd (β-γ)
  rw [bell,show dot (C.cost D ν) v = _ from dot_add _ _ _,dot_add] at ht
  rw [bell] at hb
  linarith only [ht,hb,hs,mul_le_mul_of_nonneg_left hg hθ.1.le]

theorem Regular.next (H : T.Regular θ F) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hf : ∀ β x, U β x = U β (C.proj D x))
    (he : ∀ β, C.Equation D ν β θ (F β) (U β)) : T.Regular θ U := by
  refine ⟨hf,?_,fun β => (he β).convex h hS.1 hθ.1.le (H.lip β) (H.convex β),
    H.compare_next h hS hθ he⟩
  intro β x
  obtain ⟨u,hu,hb⟩ := (he β).attained (C.proj_tangent D x)
  rw [hf β x,← hb]
  exact (hs.cost_nonneg hu).trans
    (bell_lower h hS.1 hθ.1.le (fun _ _ => H.nonneg β _) (C.proj_tangent D x) _ _)

theorem regular (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    T.Regular θ (C.horizon D ν θ n) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl,fun _ _ => le_rfl,fun _ => ?_,?_⟩
    · exact convexOn_const _ (tangent d).convex
    · intro β γ x hx y hy
      exact le_add_of_nonneg_right
        (T.charge_nonneg hθ.2 _ ((tangent d).sub_mem hx hy))
  | succ n ih =>
    apply ih.next h hS hs hθ
    · intro β x
      simp only [horizon,update,C.proj_proj]
    · intro β
      exact update_eq h hS.1 hs β hθ.1.le (ih.lip β) (fun x _ => ih.nonneg β x)
        (fun x _ => ih.factor β x)

theorem equation (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (β : ℝ) :
    C.Equation D ν β θ (C.horizon D ν θ n β) (C.horizon D ν θ (n+1) β) := by
  have H := T.regular h hS hs hθ n
  exact update_eq h hS.1 hs β hθ.1.le (H.lip β) (fun x _ => H.nonneg β x)
    (fun x _ => H.factor β x)

end TrackingData
end Cut
end Whittle
