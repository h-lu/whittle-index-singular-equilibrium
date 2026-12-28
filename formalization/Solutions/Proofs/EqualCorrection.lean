/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EqualEndpoint

/-! # Common first bias derivatives and the optimal occupation of the priority rule -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open scoped ContDiff
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ}
    (H : BranchData C D ν .optimum)
    (hu : D.Uniform C.q C.p) (he : C.JW D ν β = C.JOpt D ν β)
include H hu he

theorem equal_projected_smooth :
    ∃ a : ℝ, C.projectedSmooth D (C.hW D ν β) =
      C.projectedSmooth D (C.v D ν β) + fun _ => a := by
  obtain ⟨a,ha⟩ := H.equal_bias hu he
  refine ⟨a,funext fun m => ?_⟩
  have hi : Integrable (fun z => C.v D ν β (C.proj D (m+z))) (C.noise D) :=
    (H.bias_profile.shift β m).integrable
  rw [Pi.add_apply,Cut.projected_formula,Cut.projected_formula]
  simp_rw [ha _ (C.proj_tangent D _)]
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]

theorem equal_jet {n : ℕ} (hn : n ≠ 0) :
    iteratedFDeriv ℝ n (C.projectedSmooth D (C.hW D ν β)) =
      iteratedFDeriv ℝ n (C.projectedSmooth D (C.v D ν β)) := by
  obtain ⟨a,ha⟩ := H.equal_projected_smooth hu he
  have ht : ContDiff ℝ n (C.projectedSmooth D (C.v D ν β)) :=
    (H.bias_smooth β).of_le (by simp)
  rw [ha,iteratedFDeriv_add ht contDiff_const,iteratedFDeriv_const_of_ne hn,add_zero]

theorem equal_correction :
    C.correctionCost D ν β .priority = C.correctionCost D ν β .optimum := by
  funext z
  simp only [Cut.correctionCost,Cut.bias,Cut.correction,contract2,contract3,
    H.equal_jet hu he (show 2 ≠ 0 by decide),H.equal_jet hu he (show 3 ≠ 0 by decide)]

theorem priority_occupation :
    graphLaw (C.w β) (C.mu D β) ∈ C.occupations D ν β := by
  have P := H.priority_data hu
  have h := P.priority_pair β
  have hw := H.priority_selects hu he
  have hz : ∀ᵐ z ∂graphLaw (C.w β) (C.mu D β), z.2 = C.w β z.1 :=
    (ae_map_iff (measurable_id.prodMk hw.1).aemeasurable
      (measurableSet_eq_fun measurable_snd (hw.1.comp measurable_fst))).mpr
        (ae_of_all _ fun _ => rfl)
  refine ⟨h.prob,?_,(h.face.and hz).mono fun z hv =>
    ⟨hv.1.1,hv.2.symm ▸ hw.2 z.1 hv.1.1⟩,h.fixed⟩
  obtain ⟨B,hB,hb⟩ := P.face_bound (show 0 < |β|+1 by positivity)
  have hm : Continuous (fun z : V d × V d => ‖z.1‖+‖z.2‖) := by fun_prop
  apply ((h.powers 1).const_mul (1+B)).mono' hm.aestronglyMeasurable
  filter_upwards [h.face] with z hv
  have ht := hb β (le_add_of_nonneg_right zero_le_one) _ (C.proj_mem D z.1) z.2 hv.2
  rw [Real.norm_of_nonneg (by positivity),pow_one]
  linarith only [ht,mul_le_mul_of_nonneg_left (C.norm_proj D z.1) hB.le]

theorem priority_difference :
    C.SW D ν β = C.SOpt D ν β +
      ∫ x, C.linearGap D ν β .optimum x (C.w β x) ∂C.mu D β := by
  have h := (H.priority_data hu).priority_pair β
  have ht := H.opt_pair (H.priority_occupation hu he)
  have ha := (ht.cost_formula H).2
  rw [← H.equal_correction hu he] at ha
  have hi := (h.cost_formula (H.priority_data hu)).1
  have hj := ht.gap_integral H
  unfold graphLaw at ha hi hj
  have hm := (measurable_id.prodMk (C.w_measurable β)).aemeasurable (μ := C.mu D β)
  rw [integral_map hm hi.aestronglyMeasurable,integral_map hm hj.aestronglyMeasurable] at ha
  rw [H.optimal_mean]
  exact ha

end Support.BranchData
end Whittle
