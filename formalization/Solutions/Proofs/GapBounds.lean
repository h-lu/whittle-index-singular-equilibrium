/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondGap

/-! # Absorbing the perturbation with the quadratic residual and rounding on the same support -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos)
variable {s r t A M d₀ f g : ℝ}

theorem absorb_square (hM : 0 < M) (hd : d₀^2 ≤ M*f) (w : ℝ) :
    w*d₀ ≤ f + M*w^2 := by
  apply le_of_mul_le_mul_left _ hM
  nlinarith only [hd,sq_nonneg (M*w-d₀),sq_nonneg d₀,sq_nonneg (M*w)]

theorem absorb_gaussian (hM : 0 < M) (ht : 0 ≤ t)
    (hs : 1 ≤ s) (hr : s ≤ r)
    (hd : d₀^2 ≤ expQuad M s*f) (hg : -(A*s*d₀) ≤ g) :
    -(expQuad (M*A^2+(M+2)) r*t^2) ≤ f+t*g := by
  have h := absorb_square (expQuad_pos hM s) hd (t*A*s)
  have hm := mul_le_mul_of_nonneg_left hg ht
  have he : expQuad M s*(t*A*s)^2 ≤ expQuad (M*A^2+(M+2)) r*t^2 := by
    have hp : s^2 ≤ exp (2*r^2) := by
      refine le_trans (pow_le_pow_left₀ (by linarith) (show s ≤ 1+r by linarith) 2) ?_
      simpa using poly_gauss (hs.trans hr) 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (expQuad_combine (by positivity : 0 ≤ M*A^2)
        (le_add_of_nonneg_right (by positivity : 0 ≤ M+2))
        (le_add_of_nonneg_left (by positivity)) r) (sq_nonneg _))
    rw [expQuad,add_mul M 2,Real.exp_add,
      show M*exp (M*s^2)*(t*A*s)^2 = M*A^2*(exp (M*s^2)*s^2)*t^2 by ring]
    have hs' : 0 ≤ s := by linarith
    gcongr
  linarith only [hm,h,he]

namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ}
variable (H : BranchData C D ν .optimum)
include H

theorem lower_gap (hR : 0 < R) :
    ∃ P : ℝ, 0 < P ∧ ∀ β, |β| ≤ R → ∀ x ∈ tangent d, ∀ u ∈ C.actions β x,
      ∀ r, size x u ≤ r → ∀ t, 0 ≤ t →
        -(expQuad P r*t^2) ≤ C.residual D ν β x u + t*secondGap C D ν β .optimum x u := by
  obtain ⟨A,_,ha⟩ := H.gap_lip hR
  obtain ⟨M,hM,hm⟩ := H.2.1.near_minimum H.1 H.2.2.2 H.2.2.1 hR
  refine ⟨M*A^2+(M+2),by positivity,?_⟩
  intro β hβ x hx u hu r hr t ht
  obtain ⟨v,hv,hd⟩ := hm β hβ x hx u hu
  refine absorb_gaussian hM ht (size_one x u) hr hd ?_
  linarith only [(abs_le.mp (ha _ hβ x hx u v hv)).1,H.gap_nonneg hx hv]

theorem rounded_gap (hR : 0 < R) :
    ∃ P : ℝ, 0 < P ∧ ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let β := b.beta C.q
      let x := C.X b m
      let u := C.U b m l
      ∀ σ, C.LinearSelects D ν β σ → NearRound C b m l (σ x) →
      |C.residual D ν β x u + b.t*secondGap C D ν β .optimum x u| ≤ P*b.t^2*size x u ∧
        C.residual D ν β x u ≤ P*b.t^2 := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  obtain ⟨K,hK,hk⟩ := T.face_residual H.2.1 H.1 H.2.2.2
  obtain ⟨A,hA,ha⟩ := H.gap_lip hR
  refine ⟨K*(d:ℝ)^2 + A*d + 1,by positivity,?_⟩
  intro b hw m l hf β x u σ hσ hn
  have hx := H.2.1.X_mem hf.1
  have hu := H.2.1.U_mem hf
  have hv := hσ.1.2 x hx
  have hd := hn.norm hv.1
  have ht := b.t_pos
  have h₁ := (hk β x hx _ hv u hu (fun i => (hn.approx hv.1 i).2) H.2.2.1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hK)
  have h₂ := ha _ hw x hx u _ hv
  rw [H.gap_zero hx hσ,sub_zero] at h₂
  have hs := size_pos x u
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hA hs.le))
  have hp : 0 ≤ A*d := by positivity
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (H.residual_pos hx hu),abs_mul,abs_of_pos ht]
    refine (add_le_add (h₁.trans (le_mul_of_one_le_right
      (by positivity) (size_one x u))) (mul_le_mul_of_nonneg_left h₃ ht.le)).trans ?_
    linarith only [mul_nonneg (sq_nonneg b.t) hs.le]
  exact h₁.trans (by rw [mul_pow,← mul_assoc]; gcongr; linarith only [hp])

end Support.BranchData
end Whittle
