/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BellmanChoice

/-! # Joint control of state and quota differences at every discount -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y u v : V d} {ν β γ θ δ : ℝ}

structure TrackingData (C : Cut d) (D : Arm d) (ν : ℝ) where
  G : V d → ℝ
  L : ℝ
  H : C.Track D G L
  A : ℝ
  nonneg : 0 ≤ A
  shift : ∀ δ, ‖C.B D (C.w δ 0)‖ ≤ A*|δ|

theorem Singular.trackingData (h : C.Singular D) (hS : D.Standard) (ν : ℝ) :
    Nonempty (C.TrackingData D ν) := by
  obtain ⟨G,L,H⟩ := h.potential hS
  obtain ⟨A,hA,ha⟩ := C.shift_drift D
  exact ⟨G,L,H,A,hA,ha⟩

namespace TrackingData
variable (T : C.TrackingData D ν)

def P := ‖C.cost D ν‖ * T.L
def K := T.P * T.L
def Q := 2*‖C.cost D ν‖ + T.K*T.A

theorem p_nonneg : 0 ≤ T.P := mul_nonneg (norm_nonneg _) T.H.pos.le
theorem k_nonneg : 0 ≤ T.K := mul_nonneg T.p_nonneg T.H.pos.le
theorem q_nonneg : 0 ≤ T.Q :=
  add_nonneg (by positivity) (mul_nonneg T.k_nonneg T.nonneg)

def charge (θ δ : ℝ) (x : V d) := T.P * T.G x + T.Q * |δ| / (1-θ)

theorem charge_nonneg (hθ : θ < 1) (δ : ℝ) (hx : x ∈ tangent d) :
    0 ≤ T.charge θ δ x :=
  add_nonneg (mul_nonneg T.p_nonneg ((norm_nonneg _).trans (T.H.lower _ hx)))
    (div_nonneg (mul_nonneg T.q_nonneg (abs_nonneg _)) (sub_nonneg.mpr hθ.le))

theorem charge_zero (θ : ℝ) (x : V d) : T.charge θ 0 x ≤ T.K*‖x‖ := by
  simp only [charge,abs_zero,mul_zero,zero_div,add_zero,K,mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.H.upper x) T.p_nonneg

theorem step (h : C.Singular D) (hD : D.Stochastic) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ tangent d) (δ : ℝ) :
    dot (C.cost D ν) (C.returnChanges x) + dot (C.cost D ν) (C.w δ 0) +
      θ * T.charge θ δ (C.returnDrift D x + C.B D (C.w δ 0)) ≤ T.charge θ δ x := by
  let z := C.B D (C.w δ 0)
  let y := C.returnDrift D x + z
  have hy : y ∈ tangent d := (tangent d).add_mem (h.return_mem hD hx) (C.B_mem hD _)
  have he := (le_abs_self _).trans (T.H.lip y (C.returnDrift D x))
  rw [show y - C.returnDrift D x = z from add_sub_cancel_left ..] at he
  have ht : T.P*T.G y + T.P*‖x‖ ≤ T.P*T.G x + T.K*T.A*|δ| := by
    have ha : T.G y + ‖x‖ ≤ T.G x + T.L*(T.A*|δ|) := by
      have hz : ‖z‖ ≤ T.A*|δ| := T.shift _
      linarith only [he,T.H.step _ hx,mul_le_mul_of_nonneg_left hz T.H.pos.le]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left ha T.p_nonneg]
  have h₁ : dot (C.cost D ν) (C.returnChanges x) ≤ T.P*‖x‖ :=
    (le_abs_self _).trans ((abs_dot _ _).trans ((mul_le_mul_of_nonneg_left
      (T.H.changes _ hx) (norm_nonneg _)).trans_eq (mul_assoc ..).symm))
  have h₂ : dot (C.cost D ν) (C.w δ 0) ≤ ‖C.cost D ν‖*(2*|δ|) :=
    (le_abs_self _).trans ((abs_dot _ _).trans
      (mul_le_mul_of_nonneg_left (C.w_shift δ) (norm_nonneg _)))
  have hv := mul_le_of_le_one_left
    (mul_nonneg T.p_nonneg ((norm_nonneg _).trans (T.H.lower y hy))) hθ.2.le
  have hq := div_mul_cancel₀ (T.Q*|δ|) (sub_pos.mpr hθ.2).ne'
  have ha : T.Q = 2*‖C.cost D ν‖ + T.K*T.A := rfl
  change _ + θ * T.charge θ δ y ≤ _
  unfold charge
  linarith only [h₁,h₂,hv,hq,ht,congrArg (· * |δ|) ha]

def Compares (T : C.TrackingData D ν) (θ : ℝ) (F : ℝ → V d → ℝ) :=
  ∀ β γ, ∀ x ∈ tangent d, ∀ y ∈ tangent d, F β x ≤ F γ y + T.charge θ (β-γ) (x-y)

theorem value_lip {F : ℝ → V d → ℝ} (he : T.Compares θ F)
    (hf : ∀ β x, F β x = F β (C.proj D x)) (β : ℝ) : ValueLip (F β) T.K := by
  have ht (x y) : F β x - F β y ≤ T.K * ‖x-y‖ := by
    have ha := he β β _ (C.proj_tangent D x) _ (C.proj_tangent D y)
    rw [sub_self,← map_sub,← hf,← hf] at ha
    exact (sub_le_iff_le_add'.mpr ha).trans ((T.charge_zero θ _).trans
      (mul_le_mul_of_nonneg_left (C.norm_proj _ _) T.k_nonneg))
  refine ⟨T.k_nonneg,fun x y => abs_le.mpr ⟨?_,ht x y⟩⟩
  have hb := ht y x
  rw [norm_sub_rev] at hb
  linarith

end TrackingData
end Cut
end Whittle
