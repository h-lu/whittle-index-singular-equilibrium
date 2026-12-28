/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WindowDrift

/-! # Subtracting a common component after projection with a bound before projection -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R M a K B b : ℝ} {i : Branch}
    {μ σ : Measure (V d)} {x : V d} {g : ℝ → V d → ℝ}
    {W : ℝ → V d → ℝ} {φ : V d → ℝ}

theorem subtract_push [IsFiniteMeasure μ] {Y : V d → V d} {f G : V d → ℝ}
    (hY : Measurable Y) (hl : σ ≤ μ.map Y) (hf : Continuous f)
    (hi : Integrable (fun z => f (Y z)) μ) (hj : Integrable G μ)
    (hfg : ∀ᵐ z ∂μ, |f (Y z)| ≤ G z) (hb : ∀ z, b ≤ G z) :
    |(∫ z, f (Y z) ∂μ) - ∫ y, f y ∂σ| ≤ (∫ z, G z ∂μ) - b * σ.real Set.univ := by
  have := finite_of_le hl
  let h := fun y => max |f y| b
  have ht := (integrable_map_measure hf.aestronglyMeasurable hY.aemeasurable).mpr hi
  have hu : Integrable h (μ.map Y) := ht.abs.sup (integrable_const _)
  have he := subtract_minor hl ht hu (ae_of_all _ fun _ => le_max_left _ _)
    (fun _ => le_max_right _ _)
  have hv := (integrable_map_measure hu.aestronglyMeasurable hY.aemeasurable).mp hu
  rw [integral_map hY.aemeasurable ht.aestronglyMeasurable,
    integral_map hY.aemeasurable hu.aestronglyMeasurable] at he
  exact he.trans (sub_le_sub (integral_mono_ae hv hj
    (hfg.mono fun z hz => max_le hz (hb z))) le_rfl)

namespace Cut

def Weighted (C : Cut d) (D : Arm d) (W : V d → ℝ) (B K b : ℝ) (g : V d → ℝ) :=
  ∀ x ∈ tangent d, |g (C.proj D x)-b| ≤ K*(B+W x)

namespace WindowDrift
variable (T : C.WindowDrift D ν R i W φ M a)
include T

theorem nonneg (hβ : |β| ≤ R) (hx : x ∈ tangent d) : 0 ≤ W β x :=
  nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (1+‖x‖)^(growth i)).trans
    (T.lower β hβ x hx)) T.pos

theorem subtract (H : BranchData C D ν i) (hβ : |β| ≤ R) (hx : x ∈ tangent d)
    (F : C.Profile D k g) (hK : 0 ≤ K) (ht : C.Weighted D (W β) B K b (g β))
    (hσ : σ ≤ C.arrival D (C.projectedMean D ν β i (C.proj D x))) :
    |C.Ykernel D ν β i (g β) (C.proj D x) - b - ∫ y, g β (C.proj D y)-b ∂σ| ≤
      K * (B + a*W β x + (∫ z, φ z ∂C.noise D) - B*σ.real Set.univ) := by
  let Y := C.nextY D ν β i (C.proj D x)
  let f := fun y => g β (C.proj D y)-b
  let G := fun z => K * (B+a*W β x+φ z)
  have hY : Measurable Y := C.arrival_meas D _
  have hf : Continuous f := (F.cont_fixed β).sub continuous_const
  have he (z) : f (Y z) = g β (Y z) - b := by
    unfold f
    rw [proj_self (C.nextY_mem D ν β i (C.proj D x) z)]
  have hi : Integrable (fun z => g β (Y z)) (C.noise D) := F.next_int _ _ _ _
  have hj : Integrable (fun z => f (Y z)) (C.noise D) := by
    simp_rw [he]
    exact hi.sub (integrable_const _)
  have hk : Integrable G (C.noise D) := ((integrable_const _).add T.int).const_mul _
  have hu : ∀ᵐ z ∂C.noise D, |f (Y z)| ≤ G z := by
    filter_upwards [(H.2.1.centered H.1.1).2.1] with z hz
    obtain ⟨v,hv,hy,hw⟩ := T.step _ hβ x hx z hz
    rw [he,show Y z = C.proj D v from hy.symm]
    exact (ht v hv).trans (mul_le_mul_of_nonneg_left (by rw [add_assoc]; exact add_le_add le_rfl hw) hK)
  have hl (z) : K*B ≤ G z := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg T.rate (T.nonneg hβ hx))).trans
      (le_add_of_nonneg_right (T.nn z))) hK
  have ha := subtract_push hY hσ hf hj hk hu hl
  simp_rw [he] at ha
  unfold G at ha
  rw [integral_sub hi (integrable_const _),integral_const,integral_const_mul,
    integral_add (integrable_const _) T.int,integral_const,probReal_univ,one_smul,one_smul] at ha
  exact ha.trans_eq (by ring)

end WindowDrift
end Cut
end Whittle
