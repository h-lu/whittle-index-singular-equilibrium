/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PoissonContinuity

/-! # Absolute integrability and telescoping of the Poisson series -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R M r : ℝ} {x : V d}

theorem Decays.int_series (hd : C.Decays D ν R M r) (h : C.Singular D) (hD : D.Stochastic)
    (hb : |β| ≤ R) (hx : x ∈ tangent d) :
    Integrable (fun z => C.hW D ν β (x+z)) (C.noise D) ∧
    (∫ z, C.hW D ν β (x+z) ∂C.noise D) =
      ∑' n, ∫ z, C.wSeries D ν β (x+z) n ∂C.noise D := by
  let F := fun n (z : V d) => C.wSeries D ν β (x+z) n
  let g := fun z : V d => 1 + ‖x+z‖
  have hZ : Integrable (fun z => ‖z‖) (C.noise D) := IsGaussian.integrable_id.norm
  have hi : ∀ n, Integrable (F n) (C.noise D) := by
    intro n
    obtain ⟨K,hk⟩ := C.reward_lip D ν n
    exact (hk.shift hZ β x).sub (integrable_const _)
  have hg : Integrable g (C.noise D) :=
    (integrable_const _).add ((integrable_const x).add IsGaussian.integrable_id).norm
  have hs : Summable fun n => ∫ z, ‖F n z‖ ∂C.noise D := by
    refine (hd.geo (∫ z, g z ∂C.noise D)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun z => norm_nonneg _),
      ← integral_const_mul]
    apply integral_mono_ae (hi n).norm (hg.const_mul _)
    filter_upwards [(h.centered hD).2.1] with z hz
    exact (Real.norm_eq_abs _).trans_le (hd.2.2.2 β hb _ ((tangent d).add_mem hx hz) n)
  refine ⟨?_,(integral_tsum_of_summable_integral_norm hi hs).symm⟩
  have ha : AEStronglyMeasurable (fun z => C.hW D ν β (x+z)) (C.noise D) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun s : Finset ℕ => fun z => ∑ n ∈ s, F n z)
    · exact fun s => (integrable_finsetSum _ fun n _ => hi n).aestronglyMeasurable
    · filter_upwards [(h.centered hD).2.1] with z hz
      exact (hd.series hb ((tangent d).add_mem hx hz)).hasSum
  apply (hg.const_mul (M*(1-r)⁻¹)).mono' ha
  filter_upwards [(h.centered hD).2.1] with z hz
  exact (Real.norm_eq_abs _).trans_le (hd.growth hb ((tangent d).add_mem hx hz))

theorem Decays.equation (hd : C.Decays D ν R M r) (h : C.Singular D) (hD : D.Stochastic)
    (hb : |β| ≤ R) (hx : x ∈ tangent d) :
    C.hW D ν β x - C.Q D β (C.hW D ν β) x = C.wCost D ν β x - C.JW D ν β := by
  have he := (hd.int_series h hD hb (C.f_mem hD β hx)).2
  rw [Q,he,hW,(hd.series hb hx).tsum_eq_zero_add]
  suffices hq : (∑' n, ∫ z, C.wSeries D ν β (C.f D β x+z) n ∂C.noise D) =
      ∑' n, C.wSeries D ν β x (n+1) by
    rw [hq,add_sub_cancel_right]
    rfl
  apply tsum_congr
  intro n
  obtain ⟨K,hk⟩ := C.reward_lip D ν n
  change (∫ z, C.rewardIter D ν n β (C.f D β x+z) - C.JW D ν β ∂C.noise D) =
    C.rewardIter D ν (n+1) β x - _
  rw [integral_sub (hk.shift IsGaussian.integrable_id.norm β _) (integrable_const _),
    reward_succ,integral_const]
  simp only [probReal_univ,one_smul]
  rfl

end Cut
end Whittle
