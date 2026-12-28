/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SlopePositive

/-! # The exact one-cell fixed point for a small displacement of quota -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {i : State d} {x : V d} {a δ : ℝ}

def shiftOk (C : Cut d) (D : Arm d) (δ : ℝ) (i : State d) :=
  let a := |δ| / slope C D i
  let p := C.p + a • resolvent C D (C.change D i)
  D.Fixed (C.q + δ) p ∧ Regular (C.q + δ) p ∧
    priorityMass (C.q + δ) p i (!C.high i) = a ∧
    (∀ j, j ≠ i → priorityMass (C.q + δ) p j (!C.high j) = 0) ∧
    D.relaxed (C.q + δ) = D.relaxed C.q + D.index i * δ

theorem Singular.shift_side (h : C.Singular D) (hi : i = C.j ∨ i = C.ell) (ha : 0 < a)
    (he : dot C.H x - (C.q+δ) = -C.s i * a)
    (hm : simplex x) (hb : Whittle.before x C.j < C.q+δ) (ht : C.q+δ < through x C.ell) :
    C.switched (C.q+δ) x = a • e i ∧
      (0 < Arm.allocation (C.q+δ) x i ∧ Arm.allocation (C.q+δ) x i < x i) := by
  rw [h.switched_eq hm hb.le ht.le,w,he,← neg_sub (dot C.H x),he,Arm.partial_iff hm]
  rw [H_dot] at he
  rcases hi with rfl|rfl
  · rw [s_j] at he ⊢
    simp only [neg_neg,one_mul] at he ⊢
    exact ⟨by simp [ha.le],hb,by linarith⟩
  · rw [h.s_ell] at he ⊢
    exact ⟨by simp [ha.le],by rw [before_adj _ h.2.1]; linarith,ht⟩

theorem Singular.shift_point (h : C.Singular D)
    {v : V d} (hv : v - C.A D v = C.change D i)
    (he : C.switched (C.q+δ) (C.p + a • v) = a • e i)
    (hm : simplex (C.p + a • v)) (hq : 0 < C.q + δ) (hq' : C.q + δ < 1) :
    D.Fixed (C.q+δ) (C.p + a • v) := by
  refine ⟨hq,hq',hm,?_⟩
  rw [C.fluid_decomp,he,h.drift_scale,drift,B_e,← hv,add_sub_cancel]

theorem Singular.shift_ok (h : C.Singular D) (hS : D.Standard) (hi : i = C.j ∨ i = C.ell)
    (hp : 0 < slope C D i) (hd : 0 < |δ|) (hs : δ = C.s i * |δ|)
    (hq : 0 < C.q + δ) (hq' : C.q + δ < 1)
    (hy : let y := C.p + (|δ| / slope C D i) • resolvent C D (C.change D i)
          simplex y ∧ Whittle.before y C.j < C.q + δ ∧ C.q + δ < through y C.ell) :
    C.shiftOk D δ i := by
  let v := resolvent C D (C.change D i)
  let a := |δ| / slope C D i
  let y := C.p + a • v
  have ha : 0 < a := div_pos hd hp
  have he : dot C.H y - (C.q+δ) = -C.s i * a := by
    have h₁ : a * gamma C D i = δ := by
      have hh : C.s i * slope C D i = gamma C D i := by
        rw [Support.slope,← mul_assoc,← sq,C.s_sq,one_mul]
      rw [← hh,mul_left_comm]
      unfold a
      rw [div_mul_cancel₀ _ hp.ne',← hs]
    rw [gamma,vec_apply,psi] at h₁
    unfold y v
    rw [dot_add,h.H,dot_smul]
    linarith
  obtain ⟨h₁,h₂⟩ := h.shift_side hi ha he hy.1 hy.2.1 hy.2.2
  have hf := h.shift_point (C.resolve hS (C.change_mem hS.1 i)).2 h₁ hy.1 hq hq'
  have hr := (Arm.regular_iff hy.1 hq hq').mpr ⟨i,h₂,fun _ hi => Arm.partial_unique hy.1 hi h₂⟩
  have he' (k) : priorityMass (C.q + δ) y k (!C.high k) = a * (if i = k then 1 else 0) := by
    change C.switched _ y k = _
    rw [h₁,PiLp.smul_apply,smul_eq_mul,e_apply]
  refine ⟨hf,hr,by simpa using he' i,fun j hj => by simpa [Ne.symm hj] using he' j,?_⟩
  have hv : D.index i ∈ C.prices D := hi.elim (fun h' => h'.symm ▸ h.j_price hS)
    (fun h' => h'.symm ▸ h.ell_price hS)
  have hm : dualPrice D (C.q+δ) y (D.index i) := .inl ⟨i,h₂.1,h₂.2,rfl⟩
  rw [(hf.value hS hm).2,h.value hS hv]
  ring

end Cut
end Whittle
