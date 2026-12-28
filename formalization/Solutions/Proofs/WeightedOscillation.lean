/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SubtractCommon

/-! # One-step contraction of deviations from a freely chosen constant -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {a L P A K b B R β : ℝ} {k : ℕ}
  {σ : Measure (V d)} {g : V d → ℝ} {x s : V d}

theorem weights_for_contraction (ha : 0 ≤ a) (ha' : a < 1) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ H : ℝ, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ r < 1 ∧ ∀ v : ℝ, 0 ≤ v →
        B + a*v + A - B*ε ≤ r*(B+v) ∧
        (H ≤ v → B + a*v + A + (B+L)*ε ≤ r*(B+v)) := by
  let H := (2*A+2+L)/((1-a)/2)
  have hd : 0 < (1-a)/2 := by linarith
  have hh : 0 < H := div_pos (by positivity) hd
  refine ⟨H,hh,?_⟩
  intro ε hp hε
  let B := (A+1)/ε
  let r := max ((1+a)/2) (1-1/B)
  have hB : 1 ≤ B := (le_div_iff₀ hp).mpr (by linarith)
  have he : B*ε = A+1 := div_mul_cancel₀ _ hp.ne'
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hr : (1+a)/2 ≤ r := le_max_left _ _
  have hs : B-1 ≤ r*B := by
    have ht := mul_le_mul_of_nonneg_right (show 1-1/B ≤ r from le_max_right _ _) hb.le
    rwa [sub_mul,one_mul,one_div,inv_mul_cancel₀ hb.ne'] at ht
  refine ⟨B,r,hB,lt_of_lt_of_le (by linarith) hr,
    max_lt (by linarith) (sub_lt_self _ (by positivity)),?_⟩
  intro v hv
  have ht := mul_le_mul_of_nonneg_right hr hv
  constructor
  · linarith [mul_le_mul_of_nonneg_right ha'.le hv]
  · intro h
    have h₁ := (div_le_iff₀ hd).mp h
    linarith [mul_le_mul_of_nonneg_left hε hL]

theorem Gauge.common_part (hg : C.Gauge D k L P a) (h : C.Singular D) (hD : D.Stochastic)
    (hR : 0 ≤ R) (hβ : |β| ≤ R) (hx : x ∈ tangent d) (hK : 0 ≤ K)
    (hA : C.Around D k B K b g) (hi : Integrable (fun z => g (C.f D β x + z)) (C.noise D))
    (hf : C.Factors D g) (hc : Continuous g) (hσ : σ ≤ C.noise D)
    (hs : s ∈ tangent d) (he : C.proj D (C.f D β x + s) = 0)
    (ht : σ.map (s + ·) ≤ C.noise D) :
    |C.Q D β g x - b - ∫ z, g z - b ∂σ| ≤
      K * (B + a*C.gauge D k x + C.driftConstant D P R - B*σ.real Set.univ) := by
  have hm : Measurable (s + ·) := measurable_const.add measurable_id
  have hu := hg.subtract h hD hR hβ hx hK hA hi ht
  have hi' : Continuous (fun z => g (C.f D β x + z) - b) :=
    (hc.comp (continuous_const.add continuous_id)).sub continuous_const
  have hj : (∫ z, g (C.f D β x + z) - b ∂σ.map (s + ·)) = ∫ z, g z - b ∂σ := by
    rw [integral_map hm.aemeasurable hi'.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [((h.centered hD).2.1).filter_mono (ae_mono hσ)] with z hz
    rw [← add_assoc]
    exact congrArg (· - b) (hf.eq ((tangent d).add_mem
      ((tangent d).add_mem (C.f_mem hD β hx) hs) hz) hz (by rw [map_add,he,zero_add]))
  have he' : (σ.map (s + ·)).real Set.univ = σ.real Set.univ := by
    rw [measureReal_def,Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measureReal_def]
  rwa [hj,he'] at hu

theorem Gauge.whole (hg : C.Gauge D k L P a) (h : C.Singular D) (hD : D.Stochastic)
    (hR : 0 ≤ R) (hβ : |β| ≤ R) (hx : x ∈ tangent d) (hK : 0 ≤ K)
    (hA : C.Around D k B K b g) (hi : Integrable (fun z => g (C.f D β x + z)) (C.noise D)) :
    |C.Q D β g x - b| ≤ K * (B + a*C.gauge D k x + C.driftConstant D P R) := by
  have ht := hg.subtract h hD hR hβ hx hK hA hi (show 0 ≤ C.noise D from fun _ => zero_le)
  simpa using ht

theorem Gauge.center_bound (hg : C.Gauge D k L P a) (h : C.Singular D) (hD : D.Stochastic)
    (hK : 0 ≤ K) (hA : C.Around D k B K b g) (hσ : σ ≤ C.noise D)
    (hz : ∀ᵐ z ∂σ, ‖z‖ ≤ 1) :
    |∫ z, g z - b ∂σ| ≤ K * (B + L) * σ.real Set.univ := by
  have := finite_of_le hσ
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [((h.centered hD).2.1).filter_mono (ae_mono hσ),hz] with z ht hu
  rw [Real.norm_eq_abs]
  exact (hA z ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ((hg.upper z).trans (mul_le_of_le_one_right (zero_le_one.trans hg.Lip) hu)) _) hK)

end Cut
end Whittle
