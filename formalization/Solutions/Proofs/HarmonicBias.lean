/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CommonMean
public import Solutions.Proofs.ControlOccupation

/-! # Subharmonic Lipschitz functions for balanced occupations are constant on the quotient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {β K L : ℝ}
    {μ : Measure (V d × V d)} {f g : V d → ℝ}

theorem ValueLip.difference (hf : ValueLip f K) (hg : ValueLip g L) :
    ValueLip (fun x => f x - g x) (K+L) := by
  refine ⟨add_nonneg hf.pos hg.pos,fun x y => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.bound x y) (hg.bound x y))

theorem ValueLip.absolute (hf : ValueLip f K) : ValueLip (fun x => |f x|) K :=
  ⟨hf.pos,fun x y => (abs_abs_sub_abs_le_abs_sub _ _).trans (hf.bound x y)⟩

theorem Cut.Singular.smooth_zero (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D)
    (hg : ValueLip g K) (hf : C.Factors D g) (hp : ∀ y ∈ tangent d, 0 ≤ g y)
    {x : V d} (hx : x ∈ tangent d) (he : C.smooth D g x = 0) :
    ∀ y ∈ tangent d, g y = 0 := by
  have ha : 0 ≤ᵐ[C.noise D] fun z => g (x+z) :=
    (h.centered hD).2.1.mono fun z hz => hp _ ((tangent d).add_mem hx hz)
  exact h.of_noise_zero hD hr hg.cont hf hx
    ((integral_eq_zero_iff_of_nonneg_ae ha (hg.shift C D x)).mp he)

namespace Support.Balanced
variable (H : Balanced C D β μ)
include H

theorem harmonic (hg : ValueLip g K)
    (ht : ∀ᵐ z ∂μ, g z.1 ≤ C.smooth D g (C.drift D z.1 z.2)) :
    ∀ᵐ z ∂μ, C.smooth D g (C.drift D z.1 z.2) = g z.1 := by
  have := H.1
  have hi := hg.comp_int measurable_fst H.first.norm
  have hj := (hg.smooth C D).comp_int (C.drift_cont D).measurable H.drift_int.norm
  have hn : 0 ≤ᵐ[μ] (fun z => C.smooth D g (C.drift D z.1 z.2) - g z.1) :=
    ht.mono fun _ hz => sub_nonneg.mpr hz
  have he : ∫ z, C.smooth D g (C.drift D z.1 z.2) - g z.1 ∂μ = 0 := by
    rw [integral_sub hj hi,H.test hg,sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae hn (hj.sub hi)).mp he).mono fun _ hz =>
    sub_eq_zero.mp hz

theorem ordered (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D)
    (hg : ValueLip g K) (hf : C.Factors D g)
    (ht : ∀ᵐ z ∂μ, g z.1 ≤ C.smooth D g (C.drift D z.1 z.2)) :
    (∀ x ∈ tangent d, 0 ≤ g x) ∨ (∀ x ∈ tangent d, g x ≤ 0) := by
  have := H.1
  let G := fun x => |g x|
  have hG : ValueLip G K := hg.absolute
  have he := H.harmonic hg ht
  have he' := H.harmonic hG (by
    filter_upwards [he] with z hz
    unfold G
    rw [← hz,Cut.smooth,Cut.smooth]
    exact abs_integral_le_integral_abs)
  obtain ⟨z,⟨hz,_⟩,ha,hb⟩ := (H.2.2.1.and (he.and he')).exists
  let m := C.drift D z.1 z.2
  have hm : m ∈ tangent d := C.drift_mem hD hz _
  rcases le_total 0 (g z.1) with hp|hp
  · have hq : C.smooth D (fun y => G y - g y) m = 0 := by
      rw [Cut.smooth,integral_sub (hG.shift C D m) (hg.shift C D m)]
      change C.smooth D G _ - C.smooth D g _ = _
      rw [ha,hb,show G z.1 = g z.1 from abs_of_nonneg hp,sub_self]
    have hl := h.smooth_zero hD hr (hG.difference hg)
      (by intro x hx; dsimp [G]; rw [hf _ hx]) (fun _ _ => sub_nonneg.mpr (le_abs_self _)) hm hq
    exact Or.inl fun x hx => abs_eq_self.mp (sub_eq_zero.mp (hl x hx))
  have hg' : ValueLip (fun y => -g y) K :=
    ⟨hg.pos,fun x y => by rw [neg_sub_neg,abs_sub_comm]; exact hg.bound x y⟩
  have hq : C.smooth D (fun y => G y - -g y) m = 0 := by
    rw [Cut.smooth,integral_sub (hG.shift C D m) (hg'.shift C D m),integral_neg]
    change C.smooth D G _ - -C.smooth D g _ = _
    rw [ha,hb,show G z.1 = -g z.1 from abs_of_nonpos hp,sub_self]
  have hl := h.smooth_zero hD hr (hG.difference hg')
    (by intro x hx; dsimp [G]; rw [hf _ hx]) (fun _ _ => sub_nonneg.mpr (neg_le_abs _)) hm hq
  exact Or.inr fun x hx => abs_eq_neg_self.mp (sub_eq_zero.mp (hl x hx))

theorem constant (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D)
    (hg : ValueLip g K) (hf : C.Factors D g)
    (ht : ∀ᵐ z ∂μ, g z.1 ≤ C.smooth D g (C.drift D z.1 z.2))
    (x : V d) (hx : x ∈ tangent d) : g x = g 0 := by
  let a := (g x+g 0)/2
  have ho := H.ordered h hD hr (hg.sub_const a) (fun y hy => by rw [hf _ hy])
    (ht.mono fun z hz => by rw [hg.smooth_sub]; exact sub_le_sub hz le_rfl)
  rcases ho with ho|ho <;> have h₁ := ho x hx <;> have h₂ := ho 0 (tangent d).zero_mem <;>
    dsimp only [a] at h₁ h₂ <;> linarith only [h₁,h₂]

end Support.Balanced
end Whittle
