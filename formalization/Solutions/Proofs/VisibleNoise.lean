/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalGaussianTails

/-! # Uniform minorization and full support for bounded shifts of the projected Gaussian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {R r : ℝ} {x m : V d}

def arrival (C : Cut d) (D : Arm d) (m : V d) :=
  (C.noise D).map (fun z => m + C.proj D z)

theorem arrival_meas (C : Cut d) (D : Arm d) (m : V d) :
    Measurable (fun z => m + C.proj D z) :=
  measurable_const.add (C.proj D).continuous.measurable

theorem Rank.arrival_minor (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic)
    (hR : 0 ≤ R) :
    ∃ σ : Measure (V d), IsFiniteMeasure σ ∧ 0 < σ Set.univ ∧
      (∀ᵐ y ∂σ, ‖y‖ ≤ 1) ∧ ∀ m ∈ C.visible D, ‖m‖ ≤ R → σ ≤ C.arrival D m := by
  obtain ⟨K,hK,hb⟩ := hr.lift_bound
  obtain ⟨η,hf,hp,ht,he⟩ := Gaussian.translated_image (h.cov_psd hD) (mul_nonneg hK hR)
  have hc := (C.proj D).continuous.measurable
  refine ⟨η.map (C.proj D),inferInstance,?_,?_,?_⟩
  · rwa [Measure.map_apply hc MeasurableSet.univ,Set.preimage_univ]
  · rw [ae_map_iff hc.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet]
    exact ht.mono fun y hy => (C.norm_proj D y).trans hy
  intro m hm hn
  obtain ⟨z,hz,hp',hb'⟩ := hb (-m)
  rw [map_neg,proj_self hm] at hp'
  rw [norm_neg] at hb'
  have hu := Measure.map_mono (he z hz (hb'.trans (mul_le_mul_of_nonneg_left hn hK)))
    (C.arrival_meas D m)
  rw [Measure.map_map (C.arrival_meas D m) (show Measurable (z + ·) from measurable_const.add measurable_id)] at hu
  simp only [Function.comp_def,map_add,hp',add_neg_cancel_left] at hu
  exact hu

theorem Rank.arrival_pos (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic)
    (hm : m ∈ C.visible D) (hx : x ∈ C.visible D) (he : 0 < r) :
    0 < C.arrival D m (Metric.ball x r) := by
  obtain ⟨u,hu⟩ := hr _ ((C.visible D).sub_mem hx hm)
  let z := linear (C.cov D) u
  have ht : m + C.proj D z = x := by rw [show C.proj D z = x-m from hu,add_sub_cancel]
  have hp : 0 < C.noise D (Metric.ball z r) := gaussian_ball (h.cov_psd hD) z ⟨u,rfl⟩ r he
  rw [arrival,Measure.map_apply (C.arrival_meas D _) measurableSet_ball]
  refine hp.trans_le (measure_mono fun y hy => ?_)
  change m+C.proj D y ∈ Metric.ball x r
  rw [Metric.mem_ball,← ht,dist_add_left,dist_eq_norm,← map_sub]
  exact (C.norm_proj D (y-z)).trans_lt (by rwa [← dist_eq_norm])

end Cut
end Whittle
