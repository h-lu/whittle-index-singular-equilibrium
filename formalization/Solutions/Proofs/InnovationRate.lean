/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WindowGeometry

/-! # One-step normal comparison for finite priority dynamics -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {T : V d →L[ℝ] V d}
    {M R K : ℝ} {s : Budget → ℝ}

structure NoiseRate (C : Cut d) (D : Arm d) (T : V d →L[ℝ] V d)
    (s : Budget → ℝ) (M : ℝ) : Prop where
  contraction : ∀ x, ‖T x‖ ≤ ‖x‖
  lower : ∀ b, b.t ≤ s b
  upper : ∀ b, s b ≤ 1
  pos : 0 < M
  error : ∀ b m l, Feasible b m l →
    RMS ((xiLaw C D b m l).map T) ((C.noise D).map T)
      (M*s b*size (C.X b m) (C.U b m l))

theorem Cut.Singular.plain_rate (h : C.Singular D) (hS : D.Standard) :
    ∃ M, NoiseRate C D (ContinuousLinearMap.id ℝ _) (fun b => Real.sqrt b.t) M := by
  obtain ⟨M,hM,he⟩ := Trial.full h hS
  refine ⟨M,fun _ => le_rfl,fun b => Real.le_sqrt_of_sq_le (by
    nlinarith [b.t_pos,b.t_le_one]),fun b => Real.sqrt_le_one.mpr b.t_le_one,hM,?_⟩
  intro b m l hf
  rw [show ⇑(ContinuousLinearMap.id ℝ (V d)) = id from rfl,Measure.map_id,Measure.map_id]
  exact he b m l hf

theorem Cut.Singular.projected_rate (h : C.Singular D) (hS : D.Standard) (hr : C.Rank D) :
    ∃ M, NoiseRate C D (C.proj D) Budget.t M := by
  obtain ⟨M,hM,he⟩ := Trial.projected h hS hr
  exact ⟨M,C.norm_proj D,fun _ => le_rfl,Budget.t_le_one,hM,he⟩

namespace NoiseRate

theorem compare (H : NoiseRate C D T s M) {b : Budget} {m l : Counts d}
    (hD : D.Stochastic) (hf : Feasible b m l) {g : V d → ℝ} (hg : WeightedTest g K)
    {J : ℝ} (hJ : 0 ≤ J) (hj : SqBound ((C.noise D).map T) id (J^2))
    {y : V d} {A B : ℝ}
    (ha : ‖C.drift D (C.X b m) (C.U b m l) - y‖ +
      M*s b*size (C.X b m) (C.U b m l) ≤ A) (hb : ‖y‖ + J ≤ B) :
    |countNext D b (fun m => g (T (C.X b m))) (m,l) -
      ∫ z, g (T (y+z)) ∂C.noise D| ≤ K*(2*(1+2*(2*B))*(2*A)+(2*A)^2) := by
  let u := C.drift D (C.X b m) (C.U b m l)
  have he : ‖T u - T y‖ ≤ ‖u-y‖ := by rw [← map_sub]; exact H.contraction _
  have hc := hg.cont
  have hi : Integrable (fun z => g (T u+z)) ((xiLaw C D b m l).map T) := by
    rw [integrable_map_measure (by fun_prop)
      T.continuous.measurable.aemeasurable]
    exact atoms.integrable _ _ _
  have hh := hg.shift (H.error b m l hf) hj hJ (T u) (T y) hi
    (hg.shift_int IsGaussian.integrable_id.norm _) ((add_le_add_left he _).trans ha)
    ((add_le_add_left (H.contraction y) _).trans hb)
  rw [integral_map T.continuous.measurable.aemeasurable
    (f := fun z => g (T y+z)) (by fun_prop)] at hh
  rw [Trial.shift_step hD hf T g hg.cont.measurable]
  simp_rw [map_add]
  exact hh

theorem quartic {s X A B : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) (hx : 1 ≤ X)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) :
    K*(2*(1+2*(2*(B*X)))*(2*(A*s*X^2))+(2*(A*s*X^2))^2) ≤
      K*(4*(1+4*B)*A + 4*A^2)*s*X^4 := by
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg hk ha) hs) (sq_nonneg X)
  have h₂ : 1+2*(2*(B*X)) ≤ (1+4*B)*X^2 := by
    nlinarith [mul_nonneg hb (show 0 ≤ X^2-X by nlinarith)]
  have h₃ := mul_nonneg (mul_nonneg hk (sq_nonneg A)) (sq_nonneg (X^2))
  linarith only [mul_le_mul_of_nonneg_left h₂ h₁,
    mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith) h₃]

end NoiseRate
end Whittle
