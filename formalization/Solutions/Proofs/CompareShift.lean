/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeightedTests

/-! # Comparison of translated one-step expectations by a coupling -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {μ ν : Measure (V d)} {g : V d → ℝ} {K J ε A B : ℝ}

theorem WeightedTest.shift_int (hg : WeightedTest g K) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z => ‖z‖) μ) (a : V d) :
    Integrable (fun z => g (a+z)) μ := by
  have hi := ((integrable_const (1+‖a‖)).add hμ).const_mul K
  refine hi.mono' (hg.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hg.growth _).trans (mul_le_mul_of_nonneg_left (by
    simp only [Pi.add_apply]
    linarith [norm_add_le a z]) hg.nonneg)

theorem WeightedTest.shift (hg : WeightedTest g K) (h : RMS μ ν ε)
    (hν : SqBound ν id (J^2)) (hJ : 0 ≤ J) (a b : V d)
    (hi : Integrable (fun z => g (a+z)) μ) (hj : Integrable (fun z => g (b+z)) ν)
    (ha : ‖a-b‖ + ε ≤ A) (hb : ‖b‖ + J ≤ B) :
    |(∫ z, g (a+z) ∂μ) - ∫ z, g (b+z) ∂ν| ≤
      K * (2*(1+2*(2*B))*(2*A) + (2*A)^2) := by
  obtain ⟨hε,ρ,⟨hp,hμ,hn⟩,hc,ht⟩ := h
  have hD : SqBound ρ (fun z => z.1-z.2) (ε^2) := ⟨hc,ht⟩
  have hS : SqBound ρ Prod.snd (J^2) := hν.pull measurable_id measurable_snd hn
  let x := fun z : V d × V d => a+z.1
  let y := fun z : V d × V d => b+z.2
  have hx : Measurable x := measurable_const.add measurable_fst
  have hy : Measurable y := measurable_const.add measurable_snd
  have hX : SqBound ρ (fun z => x z - y z) ((2*A)^2) := by
    apply (hD.affine hε (Y := fun z => x z - y z) (by fun_prop)
      (norm_nonneg (a-b)) zero_le_one (fun z => by
        unfold x y
        rw [add_sub_add_comm,one_mul]
        exact norm_add_le _ _)).mono
    rw [one_mul]
    gcongr
  have hY : SqBound ρ y ((2*B)^2) := by
    apply (hS.affine hJ hy.aestronglyMeasurable (norm_nonneg b) zero_le_one
      (fun z => by rw [one_mul]; exact norm_add_le _ _)).mono
    rw [one_mul]
    gcongr
  change ρ.map Prod.fst = μ at hμ
  change ρ.map Prod.snd = ν at hn
  subst μ ν
  rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hj.aestronglyMeasurable]
  have hA := (add_nonneg (norm_nonneg _) hε).trans ha
  have hB := (add_nonneg (norm_nonneg _) hJ).trans hb
  exact hg.bound hx hy (by positivity) (by positivity) hX hY
    (hi.comp_measurable measurable_fst) (hj.comp_measurable measurable_snd)

theorem Trial.shift_step {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    (hD : D.Stochastic) (hf : Feasible b m l) (T : V d →L[ℝ] V d)
    (g : V d → ℝ) (hg : Measurable g) :
    countNext D b (fun m => g (T (C.X b m))) (m,l) =
      ∫ z, g (T (C.drift D (C.X b m) (C.U b m l)) + z) ∂(xiLaw C D b m l).map T := by
  rw [integral_map T.continuous.measurable.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop),xiLaw,
    integral_draw hD,countNext]
  dsimp only
  rw [D.count_test hf]
  apply Finset.sum_congr rfl
  intro z _
  rw [xi,map_sub,add_sub_cancel,smul_eq_mul]

end Whittle
