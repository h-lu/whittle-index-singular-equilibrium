/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MidpointGap

/-! # Strict convexity of the Gaussian average on the visible space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K J a b : ℝ}
    {g : V d → ℝ} {x y v : V d}

theorem Factors.projected_eq (hf : C.Factors D g) (h : C.Singular D) (hD : D.Stochastic)
    (hx : x ∈ tangent d) : C.projectedSmooth D g x = C.smooth D g x := by
  unfold projectedSmooth Cut.smooth
  apply integral_congr_ae
  filter_upwards [(h.centered hD).2.1] with z hz
  simp only [Function.comp_apply,map_add,proj_proj, hf (x+z) ((tangent d).add_mem hx hz)]

theorem projected_formula (C : Cut d) (D : Arm d) (g : V d → ℝ) (x : V d) :
    C.projectedSmooth D g x = ∫ z, g (C.proj D (x+z)) ∂C.noise D := by
  simp only [projectedSmooth,smooth,Function.comp_apply,map_add,proj_proj]

theorem midGap_integral (hl : ValueLip g K) (C : Cut d) (D : Arm d) (v x : V d) :
    Integrable (fun z => midGap g v (x+z)) (C.noise D) ∧
    ∫ z, midGap g v (x+z) ∂C.noise D = midGap (C.smooth D g) v x := by
  have hi := hl.shift C D (x+v)
  have hj := hl.shift C D (x-v)
  have hk := (hl.shift C D x).const_mul 2
  simp only [midGap,show ∀ z : V d, x+z+v = x+v+z by intros; abel,
    show ∀ z : V d, x+z-v = x-v+z by intros; abel]
  refine ⟨(hi.add hj).sub hk,?_⟩
  rw [integral_sub (f := fun z => g (x+v+z)+g (x-v+z)) (hi.add hj) hk,integral_add hi hj,integral_const_mul]
  rfl

namespace Candidate
variable (H : C.Candidate D ν β K J g) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hr : C.Rank D)
include H h hS hs hr

theorem gap_pos (hv : v ∈ tangent d) (hp : C.proj D v ≠ 0) (hx : x ∈ tangent d) :
    0 < midGap (C.smooth D g) v x := by
  obtain ⟨hi,he⟩ := midGap_integral H.normal.lip C D v x
  have hn : 0 ≤ᵐ[C.noise D] (fun z => midGap g v (x+z)) :=
    (h.centered hS.1).2.1.mono fun _ hz => midGap_nonneg H.normal.convex hv
      ((tangent d).add_mem hx hz)
  rw [← he]
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro hz
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  exact hp (H.nonflat hS hs hv (h.of_noise_zero hS.1 hr (midGap_cont H.normal.lip.cont v)
    (H.normal.factor.midGap hv) hx ha))

theorem strict_smooth (hx : x ∈ tangent d) (hy : y ∈ tangent d)
    (hp : C.proj D x ≠ C.proj D y) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    C.smooth D g (a • x + b • y) < a * C.smooth D g x + b * C.smooth D g y := by
  let m := a • x + b • y
  let z := (a*b) • (x-y)
  have hz : z ∈ tangent d := (tangent d).smul_mem _ ((tangent d).sub_mem hx hy)
  have hn : C.proj D z ≠ 0 := by
    unfold z
    rw [map_smul,map_sub]
    exact smul_ne_zero (mul_pos ha hb).ne' (sub_ne_zero.mpr hp)
  have hm : m ∈ tangent d := (tangent d).convex hx hy ha.le hb.le hab
  have ht := H.gap_pos h hS hs hr hz hn hm
  have hc := H.normal.lip.smooth_convex h hS.1 H.normal.convex
  have h₁ := hc.2 hx hy (show 0 ≤ a+a*b by positivity)
    (show 0 ≤ b-a*b by nlinarith) (by linarith)
  have h₂ := hc.2 hx hy (show 0 ≤ a-a*b by nlinarith)
    (show 0 ≤ b+a*b by positivity) (by linarith)
  rw [midGap,show m+z = (a+a*b) • x + (b-a*b) • y by unfold m z; module,
    show m-z = (a-a*b) • x + (b+a*b) • y by unfold m z; module] at ht
  simp only [smul_eq_mul] at h₁ h₂
  change C.smooth D g m < _
  linarith only [h₁,h₂,ht]

theorem strict_projected :
    StrictConvexOn ℝ (C.visible D : Set (V d)) (C.projectedSmooth D g) := by
  refine ⟨(C.visible D).convex,?_⟩
  intro x hx y hy hn a b ha hb hab
  have hc := H.strict_smooth h hS hs hr (visible_mem hx) (visible_mem hy)
    (by rwa [proj_self hx,proj_self hy]) ha hb hab
  rw [H.normal.factor.projected_eq h hS.1 (visible_mem
    ((C.visible D).convex hx hy ha.le hb.le hab)),
    H.normal.factor.projected_eq h hS.1 (visible_mem hx),
    H.normal.factor.projected_eq h hS.1 (visible_mem hy)]
  exact hc

end Candidate
end Cut
end Whittle
