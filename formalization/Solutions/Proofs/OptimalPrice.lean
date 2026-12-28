/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ControlOccupation
public import Solutions.Proofs.CostLimit

/-! # Optimal Gaussian occupations, changes of price and positivity of the leading loss -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {μ : Measure (V d × V d)} {g : V d → ℝ}
    {ν ξ β K J : ℝ}

theorem dot_lip (v : V d) : ValueLip (dot v) ‖v‖ :=
  ⟨norm_nonneg _,fun x y => by rw [← dot_sub]; exact abs_dot _ _⟩

theorem Cut.Singular.smooth_dot (h : C.Singular D) (hD : D.Stochastic) (v : V d) :
    C.smooth D (dot v) = dot v := by
  have hi : Integrable (dot v) (C.noise D) := integrable_dot IsGaussian.integrable_id.norm v
  have he : ∫ z, dot v z ∂C.noise D = 0 := by
    simp only [dot_inner]
    change ∫ z, innerSL ℝ v z ∂C.noise D = 0
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      (h.centered hD).2.2.2.1,map_zero]
  funext x
  simp only [Cut.smooth,dot_add]
  rw [integral_add (integrable_const _) hi,he,integral_const]
  simp

namespace Support.Balanced
variable (H : Support.Balanced C D β μ)
include H

theorem change (h : C.Singular D) (hS : D.Standard)
    (hp : ν ∈ C.prices D) (hq : ξ ∈ C.prices D) :
    (∫ z, dot (C.cost D ξ) z.2 ∂μ) - ∫ z, dot (C.cost D ν) z.2 ∂μ =
      C.k D ξ β - C.k D ν β := by
  have := H.1
  let v := (D.gh ξ).2 - (D.gh ν).2
  have ht := H.test (dot_lip v)
  rw [h.smooth_dot hS.1] at ht
  have hi := (dot_lip v).comp_int measurable_fst H.first.norm
  have hj := (dot_lip v).comp_int (C.drift_cont D).measurable H.drift_int.norm
  have he : (fun z => dot (C.cost D ξ) z.2 - dot (C.cost D ν) z.2) =ᵐ[μ]
      fun z => (ξ-ν)*β + (dot v z.1 - dot v (C.drift D z.1 z.2)) :=
    H.2.2.1.mono fun _ hz => h.cost_change hS hp hq hz.1 hz.2
  have hu := integral_congr_ae he
  rw [integral_sub (H.dot_int _) (H.dot_int _),integral_add
    (g := fun z : V d × V d => dot v z.1 - dot v (C.drift D z.1 z.2)) (integrable_const _) (hi.sub hj),
    integral_sub hi hj,ht,sub_self,add_zero,integral_const,probReal_univ,one_smul] at hu
  exact hu.trans (C.k_change D ν ξ β).symm

theorem bellman (hg : ValueLip g K)
    (he : ∀ᵐ z ∂μ, C.bell D ν 1 g z.1 z.2 = J + g z.1) :
    (∫ z, dot (C.cost D ν) z.2 ∂μ) = J := by
  have := H.1
  have hi := hg.comp_int measurable_fst H.first.norm
  have hj := (hg.smooth C D).comp_int (C.drift_cont D).measurable H.drift_int.norm
  have ht : (fun z => dot (C.cost D ν) z.2 + C.smooth D g (C.drift D z.1 z.2)) =ᵐ[μ]
      fun z => J + g z.1 := by
    filter_upwards [he] with z hz
    rwa [Cut.bell,one_mul] at hz
  have hu := integral_congr_ae ht
  rw [integral_add (H.dot_int _) hj,integral_add (integrable_const _) hi,
    H.test hg,integral_const,probReal_univ,one_smul] at hu
  exact add_right_cancel hu

end Support.Balanced

namespace Cut
theorem Candidate.positive (H : C.Candidate D ν β K (C.JOpt D ν β) g) (h : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) : 0 < C.leadOpt D ν β := by
  obtain ⟨μ,hμ,he⟩ := H.occupation h hS hs
  have ht := hμ.change h hS hs.mem (h.endpoint_mem hS β)
  rw [C.endpoint_zero,hμ.bellman H.normal.lip he] at ht
  unfold leadOpt
  linarith only [ht,hμ.endpoint h hS hs]

theorem Singular.opt_cont (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) :
    Continuous (C.leadOpt D ν) := by
  obtain ⟨T⟩ := h.trackingData hS ν
  exact (T.opt_lip h hS hs).continuous.sub (C.k_cont D ν)

theorem Singular.opt_positive (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (β : ℝ) : 0 < C.leadOpt D ν β := by
  obtain ⟨T⟩ := h.trackingData hS ν
  exact (T.optimal h hS hs β).positive h hS hs

end Cut
end Whittle
