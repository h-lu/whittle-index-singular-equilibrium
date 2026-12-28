/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondModulus
public import Solutions.Proofs.CenteredCubic
public import Solutions.Proofs.ControlComparison

/-! # Quadratic and exponential weights on both marginals of a coupling -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos)
variable {d : ℕ} {μ ν : Measure (V d)} {c M A B ε : ℝ}

structure TangentTail (μ : Measure (V d)) (c M : ℝ) : Prop where
  carrier : ∀ᵐ z ∂μ, z ∈ tangent d
  tail : SquareTail μ c M

def quadWeight (z : V d) := (1+‖z‖)^2

def quadFactor (c M : ℝ) := Real.sqrt (exp ((4:ℝ)^2/c)*M)

namespace TangentTail

theorem mixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → V d}
    {Y : Ω → ℝ} (h : TangentTail μ c M) (hc : 0 < c) (hM : 0 ≤ M)
    (hx : Measurable X) (hm : P.map X = μ) (hy : AEStronglyMeasurable Y P)
    (he : 0 ≤ ε) (hs : SqBound P Y (ε^2)) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let G := fun z => A*(quadWeight (X z)*Y z)+B*sqWeight c (X z)
    Integrable G P ∧ (∫ z, G z ∂P) ≤ A*(quadFactor c M*ε)+B*M := by
  have hw : SqBound μ quadWeight ((quadFactor c M)^2) := by
    rw [quadFactor,Real.sq_sqrt (by positivity)]
    simpa only [SqBound,quadWeight,Real.norm_eq_abs,sq_abs,← pow_mul,
      show 2*2=4 from rfl,Nat.cast_ofNat] using h.tail.polynomial hc 4
  obtain ⟨hi,hi'⟩ := (hw.pull (by unfold quadWeight; fun_prop) hx hm).pair hs
    (by unfold quadWeight; fun_prop) hy (Real.sqrt_nonneg _) he
  have hh : SquareTail (P.map X) c M := hm.symm ▸ h.tail
  have hj : Integrable (fun z => sqWeight c (X z)) P := hh.1.comp_measurable hx
  have hj' : (∫ z, sqWeight c (X z) ∂P) ≤ M := by
    rw [← integral_map hx.aemeasurable (sqWeight_cont d c).aestronglyMeasurable]
    exact hh.2
  refine ⟨(hi.const_mul A).add (hj.const_mul B),?_⟩
  rw [integral_add (hi.const_mul A) (hj.const_mul B),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hi' ha) (mul_le_mul_of_nonneg_left hj' hb)

theorem compare {g : V d → ℝ} (h : TangentTail μ c M) (h' : TangentTail ν c M)
    (hc : 0 < c) (hM : 0 ≤ M) (hr : RMS μ ν ε)
    (hi : Integrable g μ) (hj : Integrable g ν) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : ∀ x ∈ tangent d, ∀ y ∈ tangent d, |g x - g y| ≤
      A*(quadWeight x + quadWeight y)*‖x-y‖ + B*(sqWeight c x + sqWeight c y)) :
    |(∫ x, g x ∂μ) - ∫ y, g y ∂ν| ≤ 2*(A*(quadFactor c M*ε)+B*M) := by
  obtain ⟨he,ρ,⟨hp,hμ,hν⟩,hu,hv⟩ := hr
  let Y := fun z : V d × V d => ‖z.1-z.2‖
  have hs : SqBound ρ Y (ε^2) := by
    simp only [SqBound,Y,norm_norm]
    exact ⟨hu,hv⟩
  have hy : AEStronglyMeasurable Y ρ := by unfold Y; fun_prop
  obtain ⟨hf,hf'⟩ := h.mixed hc hM measurable_fst hμ hy he hs ha hb
  obtain ⟨hk,hk'⟩ := h'.mixed hc hM measurable_snd hν hy he hs ha hb
  change ρ.map Prod.fst = μ at hμ
  change ρ.map Prod.snd = ν at hν
  subst μ ν
  have hi' : Integrable (fun z => g z.1) ρ := hi.comp_measurable measurable_fst
  have hj' : Integrable (fun z => g z.2) ρ := hj.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hj.aestronglyMeasurable,
    ← integral_sub hi' hj',← Real.norm_eq_abs,two_mul]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi'.sub hj').norm (hf.add hk) ?_).trans ?_)
  · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h.carrier,
      ae_of_ae_map measurable_snd.aemeasurable h'.carrier] with z hx hy'
    simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,Y]
    exact (hd _ hx _ hy').trans_eq (by ring)
  exact (integral_add hf hk).trans_le (add_le_add hf' hk')

end TangentTail
end Whittle
