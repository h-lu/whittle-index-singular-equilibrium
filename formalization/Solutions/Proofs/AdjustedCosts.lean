/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MeanRounding

/-! # Comparison of finite conditional costs with the Gaussian optimal objective -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {ν β K P M : ℝ} {x u w : V d} {m l : Counts d} {ρ : PMF (Pair d)}

theorem Arm.StationaryOccupation.adjust (H : D.StationaryOccupation b ρ) (f : Counts d → ℝ)
    (g : Pair d → ℝ) :
    (∫ z, g z + countNext D b f z - f z.1 ∂ρ.toMeasure) = ∫ z, g z ∂ρ.toMeasure := by
  have ht : ∫ z, f z.1 ∂ρ.toMeasure = ∫ z, countNext D b f z ∂ρ.toMeasure := by
    rw [H.onSet.real,H.onSet.real,H.test]
  rw [integral_sub (H.onSet.integrable _) (H.onSet.integrable _),
    integral_add (H.onSet.integrable _) (H.onSet.integrable _),ht,add_sub_cancel_right]

namespace Cut

def adjustedCost (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget) (z : Pair d) :=
  let g := C.v D ν (b.beta C.q)
  dot (C.cost D ν) (C.U b z.1 z.2) + countNext D b (fun m => g (C.X b m)) z - g (C.X b z.1)

theorem Candidate.objective_lip (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (hb : ∀ u, ‖C.B D u‖ ≤ P*‖u‖) (x u w : V d) :
    |C.objective D ν β x u - C.objective D ν β x w| ≤
      (‖C.cost D ν‖+K*P)*‖u-w‖ := by
  have he := (H.normal.lip.smooth C D).bound (C.drift D x u) (C.drift D x w)
  rw [show C.drift D x u - C.drift D x w = C.B D (u-w) by
    rw [drift,drift,add_sub_add_left_eq_sub,map_sub]] at he
  rw [objective,objective,add_sub_add_comm,← dot_sub,add_mul,mul_assoc K]
  exact (abs_add_le _ _).trans (add_le_add (abs_dot _ _)
    (he.trans (mul_le_mul_of_nonneg_left (hb _) H.normal.lip.pos)))

theorem TrackingData.finite_error (T : C.TrackingData D ν) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ b m l, Feasible b m l →
      ∀ σ, C.Selects D ν (b.beta C.q) σ →
      C.adjustedCost D ν b (m,l) ≤ C.JOpt D ν (b.beta C.q) +
        A*C.finiteRate D b*size (C.X b m) (C.U b m l) +
        B*‖C.U b m l - σ (C.X b m)‖ := by
  obtain ⟨M,hM,he⟩ := h.finite_lip hS
  obtain ⟨P,hP,hb⟩ := linear_bound (C.B D)
  have hk := T.k_nonneg
  refine ⟨T.K*M,‖C.cost D ν‖+T.K*P,by positivity,by positivity,?_⟩
  intro b m l hf σ hσ
  have H := T.optimal h hS hs (b.beta C.q)
  have hl := (abs_le.mp (he b m l hf _ _ H.normal.lip H.normal.factor)).2
  have hn := (abs_le.mp (H.objective_lip hb (C.X b m) (C.U b m l) (σ (C.X b m)))).2
  have hu := hσ.zero (h.X_mem hf.1)
  simp only [residual,objective] at hu hn
  unfold adjustedCost
  dsimp only
  linarith only [hl,hn,hu]

end Cut

open Timed in
theorem Support.TimedInvariant.control_cost {r A B U V : ℝ} {h : ℕ} {T : Table d}
    {π : TimedLaw d} (H : TimedInvariant C D b r h T π) (hv : ValidTable C b σ r h T)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ m l, Feasible b m l → C.adjustedCost D ν b (m,l) ≤ C.JOpt D ν (b.beta C.q) +
      A*C.finiteRate D b*size (C.X b m) (C.U b m l) + B*‖C.U b m l - σ (C.X b m)‖)
    (hu : (∫ z, Timed.joint C b T z ∂π.toMeasure) ≤ U)
    (hw : (∫ z, distance C b σ T z ∂π.toMeasure) ≤ V*b.t) (hV : 0 ≤ V) :
    (∫ z, C.adjustedCost D ν b (z.2,T z.1 z.2) ∂π.toMeasure) ≤
      C.JOpt D ν (b.beta C.q) + (A*U+B*V)*C.finiteRate D b := by
  have hf : ∀ᵐ z ∂π.toMeasure, C.adjustedCost D ν b (z.2,T z.1 z.2) ≤
      C.JOpt D ν (b.beta C.q) + A*C.finiteRate D b*Timed.joint C b T z +
        B*distance C b σ T z := by
    filter_upwards [H.onSet.ae] with z hz
    obtain ⟨hk,hm⟩ := mem_carrier.mp hz
    exact he _ _ (hv.feasible hk hm)
  refine (integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _) hf).trans ?_
  rw [integral_add (H.onSet.integrable _) (H.onSet.integrable _),
    integral_add (integrable_const _) (H.onSet.integrable _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul]
  have hi := C.finiteRate_pos D b
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg ha hi.le)
  have h₂ := mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left (C.finiteRate_lower D b) hV)) hb
  linarith only [h₁,h₂]

end Whittle
