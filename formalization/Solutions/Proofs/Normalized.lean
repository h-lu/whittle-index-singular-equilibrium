/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DiscountPaths

/-! # Normalized equations and uniform estimates before identifying the average cost -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {g f : V d → ℝ} {x : V d}
    {ν β γ θ K c R : ℝ}

def discountBias (C : Cut d) (D : Arm d) (ν β θ : ℝ) (x : V d) :=
  C.infiniteCost D ν β θ x - C.infiniteCost D ν β θ 0

structure Normalized (C : Cut d) (D : Arm d) (ν β θ K c : ℝ) (g : V d → ℝ) : Prop where
  zero : g 0 = 0
  lip : ValueLip g K
  factor : C.Factors D g
  convex : ConvexOn ℝ (tangent d : Set (V d)) g
  equation : C.Equation D ν β θ g (fun x => c+g x)

theorem Normalized.absolute (H : C.Normalized D ν β θ K c g) (x : V d) :
    |g x| ≤ K*‖x‖ := by simpa only [H.zero,sub_zero] using H.lip.bound x 0

theorem Normalized.coset (H : C.Normalized D ν β θ K c g)
    (hx : x ∈ tangent d) {z : V d} (hz : z ∈ C.invisible D) : g (x+z) = g x :=
  H.factor.eq ((tangent d).add_mem hx (invisible_mem hz)) hx
    (by rw [map_add,proj_zero hz,add_zero])

theorem bell_eq_on (h : C.Singular D) (hD : D.Stochastic) (ν θ : ℝ)
    (he : Set.EqOn g f (tangent d)) (hx : x ∈ tangent d) :
    C.bell D ν θ g x = C.bell D ν θ f x := by
  funext u
  unfold bell smooth
  congr 2
  apply integral_congr_ae
  filter_upwards [(h.centered hD).2.1] with z hz
  exact he ((tangent d).add_mem (C.drift_mem hD hx u) hz)

theorem Equation.normalize (H : C.Equation D ν β θ g g) (hg : ValueLip g K) :
    C.Equation D ν β θ (fun x => g x-g 0) (fun x => (1-θ)*g 0 + (g x-g 0)) := by
  intro x hx
  have he (u) : C.bell D ν θ (fun x => g x-g 0) x u =
      C.bell D ν θ g x u - θ*g 0 := by
    rw [bell,bell,hg.smooth_sub]
    ring
  dsimp only
  rw [show (1-θ)*g 0+(g x-g 0) = g x-θ*g 0 by ring]
  constructor
  · obtain ⟨u,hu,hb⟩ := H.attained hx
    exact ⟨u,hu,(he u).trans (by rw [hb])⟩
  · rintro _ ⟨u,hu,rfl⟩
    rw [he]
    exact sub_le_sub_right (H.le hx hu) _

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
include T h hS hs hθ

theorem normalized (β : ℝ) :
    C.Normalized D ν β θ T.K (discountedRho C D ν β θ) (C.discountBias D ν β θ) := by
  have H := T.infinite h hS hs hθ
  refine ⟨sub_self _,(H.lip β).sub_const _,fun x _ => ?_,?_,?_⟩
  · unfold discountBias
    rw [H.factor β x]
  · exact (H.convex β).sub (concaveOn_const _ (tangent d).convex)
  · rw [discountedRho,T.discounted_real h hS hs hθ β (tangent d).zero_mem]
    exact (T.fixed h hS hs hθ β).normalize (H.lip β)

theorem bias_relative (β : ℝ) :
    Set.EqOn (C.discountBias D ν β θ) (C.relative D ν β θ) (tangent d) := by
  intro x hx
  rw [relative,T.discounted_real h hS hs hθ β hx,
    T.discounted_real h hS hs hθ β (tangent d).zero_mem,discountBias]

theorem discounted_equation (β : ℝ) :
    C.Equation D ν β θ (C.relative D ν β θ)
      (fun x => discountedRho C D ν β θ + C.relative D ν β θ x) := by
  intro x hx
  have he := T.bias_relative h hS hs hθ β
  dsimp only
  rw [← bell_eq_on h hS.1 ν θ he hx,← he hx]
  exact (T.normalized h hS hs hθ β).equation _ hx

theorem rho_bound (hb : |β| ≤ R) :
    0 ≤ discountedRho C D ν β θ ∧ discountedRho C D ν β θ ≤ T.topCost R := by
  rw [discountedRho,T.discounted_real h hS hs hθ β (tangent d).zero_mem]
  exact ⟨mul_nonneg (sub_nonneg.mpr hθ.2.le) ((T.infinite h hS hs hθ).nonneg β 0),
    le_of_tendsto' ((T.limit h hS hs hθ β 0).const_mul (1-θ))
      (fun n => T.uniform h hS hs hθ hb n)⟩

theorem rho_diff (β γ : ℝ) :
    discountedRho C D ν β θ - discountedRho C D ν γ θ ≤ T.Q*|β-γ| := by
  have he := (T.infinite h hS hs hθ).compare β γ _ (tangent d).zero_mem _ (tangent d).zero_mem
  rw [sub_zero,charge,T.H.zero,mul_zero,zero_add] at he
  have ht := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hθ.2.le)
  rw [mul_add,mul_div_cancel₀ _ (sub_pos.mpr hθ.2).ne'] at ht
  unfold discountedRho
  rw [T.discounted_real h hS hs hθ β (tangent d).zero_mem,
    T.discounted_real h hS hs hθ γ (tangent d).zero_mem]
  exact sub_le_iff_le_add'.mpr ht

end TrackingData
end Cut
end Whittle
