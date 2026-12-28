/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RankShifts

/-! # Removing a shared part of the transition when estimating a weighted test -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {μ σ : Measure (V d)} {f g : V d → ℝ}

theorem subtract_minor [IsFiniteMeasure σ] (hl : σ ≤ μ) (hi : Integrable f μ)
    (hj : Integrable g μ) (hfg : ∀ᵐ x ∂μ, |f x| ≤ g x)
    {b : ℝ} (hb : ∀ x, b ≤ g x) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂σ| ≤ (∫ x, g x ∂μ) - b * σ.real Set.univ := by
  have ht : b * σ.real Set.univ ≤ ∫ x, g x ∂σ := by
    simpa only [integral_const,smul_eq_mul,mul_comm b] using
      (integral_mono (integrable_const _) (hj.mono_measure hl) hb)
  have h1 := integral_mono_measure hl (f := g - f)
    (hfg.mono fun x hx => sub_nonneg.mpr ((le_abs_self _).trans hx)) (hj.sub hi)
  have h2 := integral_mono_measure hl (f := g + f)
    (hfg.mono fun x hx => by
      change 0 ≤ g x + f x
      linarith [(abs_le.mp hx).1]) (hj.add hi)
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub hj hi,integral_add hj hi,
    integral_sub (hj.mono_measure hl) (hi.mono_measure hl),
    integral_add (hj.mono_measure hl) (hi.mono_measure hl)] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

namespace Cut
variable {D : Arm d} {C : Cut d} {k : ℕ} {L P a R B K b β : ℝ} {x s : V d}

def Around (C : Cut d) (D : Arm d) (k : ℕ) (B K b : ℝ) (g : V d → ℝ) :=
  ∀ x ∈ tangent d, |g x - b| ≤ K * (B + C.gauge D k x)

def driftConstant (C : Cut d) (D : Arm d) (P R : ℝ) :=
  P * (R + ∫ z, ‖z‖ ∂C.noise D)

theorem noise_int (C : Cut d) (D : Arm d) : Integrable (fun z => ‖z‖) (C.noise D) :=
  IsGaussian.integrable_id.norm

theorem driftConstant_nonneg (C : Cut d) (D : Arm d) (hP : 0 ≤ P) (hR : 0 ≤ R) :
    0 ≤ C.driftConstant D P R := mul_nonneg hP (add_nonneg hR (integral_nonneg norm_nonneg))

theorem Gauge.subtract (hg : C.Gauge D k L P a) (h : C.Singular D) (hD : D.Stochastic)
    (hR : 0 ≤ R) (hβ : |β| ≤ R) (hx : x ∈ tangent d) (hK : 0 ≤ K)
    (hA : C.Around D k B K b g) (hi : Integrable (fun z => g (C.f D β x + z)) (C.noise D))
    (hσ : σ ≤ C.noise D) :
    |C.Q D β g x - b - ∫ z, g (C.f D β x + z) - b ∂σ| ≤
      K * (B + a*C.gauge D k x + C.driftConstant D P R - B * σ.real Set.univ) := by
  have := finite_of_le hσ
  let F := fun z => g (C.f D β x + z) - b
  let G := fun z : V d => K * (B + a*C.gauge D k x + P*(R+‖z‖))
  have ht : 0 ≤ P := zero_le_one.trans hg.beta
  have ha := hg.nonneg
  have hv := (norm_nonneg _).trans (hg.lower x)
  have hj : Integrable G (C.noise D) := ((integrable_const _).add
    (((integrable_const R).add (C.noise_int D)).const_mul P)).const_mul K
  have hp : ∀ᵐ z ∂C.noise D, |F z| ≤ G z := by
    filter_upwards [(h.centered hD).2.1] with z hz
    refine (hA _ ((tangent d).add_mem (C.f_mem hD β hx) hz)).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    rw [add_assoc]
    exact add_le_add_right ((hg.perturbed x hx β z).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hβ _) ht) _)) _
  have hu : ∀ z, K*B ≤ G z := fun z => mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg ha hv)).trans
      (le_add_of_nonneg_right (by positivity))) hK
  have hf : Integrable F (C.noise D) := hi.sub (integrable_const b)
  have he := subtract_minor hσ hf hj hp hu
  have h1 : ∫ z, F z ∂C.noise D = C.Q D β g x - b := by
    unfold F
    rw [integral_sub hi (integrable_const _),integral_const]
    simp [Q]
  have h2 : ∫ z, G z ∂C.noise D =
      K*(B + a*C.gauge D k x + C.driftConstant D P R) := by
    unfold G driftConstant
    have ht' : Integrable (fun z => P*(R+‖z‖)) (C.noise D) :=
      ((integrable_const R).add (C.noise_int D)).const_mul P
    rw [integral_const_mul,integral_add (integrable_const _) ht',
      integral_const_mul,integral_add (integrable_const R) (C.noise_int D)]
    simp
  rw [h1,h2] at he
  exact he.trans_eq (by ring)

end Cut
end Whittle
