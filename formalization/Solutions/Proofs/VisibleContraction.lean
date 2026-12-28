/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleSubtraction

/-! # Geometric contraction on a visible test uniformly over the parameter window -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut.WindowDrift
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R M a K B b : ℝ} {i : Branch}
    {σ : Measure (V d)} {x : V d} {g : ℝ → V d → ℝ}
    {W : ℝ → V d → ℝ} {φ : V d → ℝ}
    (T : C.WindowDrift D ν R i W φ M a)
include T

theorem whole (H : BranchData C D ν i) (hβ : |β| ≤ R) (hx : x ∈ tangent d)
    (F : C.Profile D k g) (hK : 0 ≤ K) (ht : C.Weighted D (W β) B K b (g β)) :
    |C.Ykernel D ν β i (g β) (C.proj D x) - b| ≤
      K * (B + a*W β x + ∫ z, φ z ∂C.noise D) := by
  simpa using T.subtract H hβ hx F hK ht (σ := 0) (fun _ => zero_le)

theorem center_bound [IsFiniteMeasure σ] (hβ : |β| ≤ R)
    (hK : 0 ≤ K) (ht : C.Weighted D (W β) B K b (g β)) (hz : ∀ᵐ y ∂σ, ‖y‖ ≤ 1) :
    |∫ y, g β (C.proj D y)-b ∂σ| ≤ K*(B+M*2^(growth i))*σ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hz] with y hy
  have hv := C.proj_tangent D y
  have hb := ht _ hv
  rw [proj_proj] at hb
  rw [Real.norm_eq_abs]
  refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((T.upper _ hβ _ hv).trans ?_)) hK)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith only [hy,C.norm_proj D y]) _) T.pos.le

theorem linear_lower (hβ : |β| ≤ R) (hx : x ∈ tangent d) :
    1+‖C.proj D x‖ ≤ M*W β x := by
  refine (add_le_add le_rfl (C.norm_proj D x)).trans (le_trans ?_ (T.lower β hβ x hx))
  cases i with
  | optimum => simp [growth]
  | priority =>
    rw [growth,sq]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

theorem contraction (H : BranchData C D ν i) (hR : 0 < R) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ r < 1 ∧
      ∀ β, |β| ≤ R → ∀ K b : ℝ, 0 ≤ K → ∀ g : ℝ → V d → ℝ, C.Profile D k g →
        C.Weighted D (W β) B K b (g β) →
        ∃ b', C.Weighted D (W β) B (K*r) b' (C.Ykernel D ν β i (g β)) := by
  have hM := T.pos
  have hA : 0 ≤ ∫ z, φ z ∂C.noise D := integral_nonneg T.nn
  obtain ⟨U,hU,hb⟩ := weights_for_contraction T.rate T.lt
    (show 0 ≤ M*2^(growth i) by positivity) hA
  obtain ⟨P,hP,hp⟩ := H.mean_bound hR
  obtain ⟨σ,hf,hz,hs,hm⟩ := H.2.2.1.arrival_minor H.2.1 H.1.1 (show 0 ≤ P*(M*U) by positivity)
  have he : 0 < σ.real Set.univ := ENNReal.toReal_pos hz.ne' (measure_ne_top _ _)
  have he' : σ.real Set.univ ≤ 1 := by
    have ht := hm 0 (C.visible D).zero_mem (by rw [norm_zero]; positivity)
    have hq := ht Set.univ
    rw [arrival,Measure.map_apply (C.arrival_meas D 0) MeasurableSet.univ,
      Set.preimage_univ,measure_univ (μ := C.noise D)] at hq
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hq
  obtain ⟨B,r,hB,hr,hr',hineq⟩ := hb _ he he'
  refine ⟨B,r,hB,hr,hr',?_⟩
  intro β hβ K b hK g F ht
  refine ⟨b + ∫ y, g β (C.proj D y)-b ∂σ,?_⟩
  intro x hx
  rw [← sub_sub,mul_assoc K r]
  have hq := hineq (W β x) (T.nonneg hβ hx)
  rcases le_total (W β x) U with hh|hh
  · have hl := (T.linear_lower hβ hx).trans (mul_le_mul_of_nonneg_left hh hM.le)
    have hu := (hp _ hβ _ (C.proj_mem D x)).trans (mul_le_mul_of_nonneg_left hl hP.le)
    have hσ := hm _ (C.mean_mem D ν β i (C.proj D x))
      ((le_add_of_nonneg_left zero_le_one).trans hu)
    exact (T.subtract H hβ hx F hK ht hσ).trans (mul_le_mul_of_nonneg_left hq.1 hK)
  · refine (abs_sub _ _).trans ((add_le_add (T.whole H hβ hx F hK ht)
      (T.center_bound hβ hK ht hs)).trans ?_)
    rw [mul_assoc K (B+_),← mul_add]
    exact mul_le_mul_of_nonneg_left (hq.2 hh) hK

end Cut.WindowDrift
end Whittle
