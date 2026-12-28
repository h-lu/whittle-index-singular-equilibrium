/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.InvariantTranslate

/-! # Contraction on the deterministic quotient without moment assumptions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ}

theorem contracting_invariant {μ : Measure (V d)} [IsFiniteMeasure μ] {g : V d → V d}
    (hc : Continuous g) (h : μ.map g = μ) (hl : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖x‖/2) :
    ∀ᵐ x ∂μ, x = 0 := by
  let q := fun x : V d => ‖x‖ / (1+‖x‖)
  have hq : Continuous q := continuous_norm.div (continuous_const.add continuous_norm)
    (fun x => by positivity)
  have hi : Integrable q μ := by
    apply Integrable.of_bound hq.aestronglyMeasurable 1
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q x from by unfold q; positivity)]
    exact (div_le_one (by positivity : 0 < 1 + ‖x‖)).mpr (by linarith)
  have hi' : Integrable (fun x => q (g x)) μ :=
    (show Integrable q (μ.map g) from h.symm ▸ hi).comp_measurable hc.measurable
  have he : ∫ x, q x - q (g x) ∂μ = 0 := by
    rw [integral_sub hi hi',← integral_map hc.aemeasurable hq.aestronglyMeasurable,h,sub_self]
  have ht : 0 ≤ᵐ[μ] (fun x => q x - q (g x)) := by
    filter_upwards [hl] with x hx
    apply sub_nonneg.mpr
    unfold q
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg x]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae ht (hi.sub hi')).mp he,hl] with x hx hy
  have hz : q x = q (g x) := sub_eq_zero.mp hx
  unfold q at hz
  rw [div_eq_div_iff (by positivity) (by positivity)] at hz
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))

namespace Cut
variable (C : Cut d) (D : Arm d)

def remainder := (C.reachable D)ᗮ.starProjection

def reduced (x : V d) := C.remainder D (C.branch D true x)

theorem remainder_ker {x} : C.remainder D x = 0 ↔ x ∈ C.reachable D := by
  rw [remainder,Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal]

theorem diff_remainder (x) : x - C.remainder D x ∈ C.reachable D := by
  have ht : x - C.remainder D x ∈ (C.reachable D)ᗮᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  rwa [Submodule.orthogonal_orthogonal] at ht

theorem reduced_comp (x : V d) : C.reduced D (C.remainder D x) = C.reduced D x := by
  have he := (C.remainder_ker D).mpr (C.reachable_branch D true (C.diff_remainder D x))
  rw [map_sub,map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem reduced_cont : Continuous (C.reduced D) :=
  (C.remainder D).continuous.comp (C.branch D true).continuous_of_finiteDimensional

variable {C D}

theorem Singular.reduced_step (h : C.Singular D) (hS : D.Standard) (x : V d) :
    C.reduced D x = C.remainder D (C.f D 0 x) := by
  have he := (C.remainder_ker D).mpr (h.mod_branch hS 0 x)
  rw [zero_smul,sub_zero,map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem Singular.reduced_iterate (h : C.Singular D) (hS : D.Standard) (x : V d) (n : ℕ) :
    (C.reduced D)^[n] (C.remainder D x) = C.remainder D ((C.f D 0)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,reduced_comp,h.reduced_step hS,Function.iterate_succ_apply']

theorem Singular.reduced_stat (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) {β : ℝ} {μ : Measure (V d)} (hI : C.WInvariant D β μ) :
    let p := fun x => C.remainder D (x - C.origin D β)
    (μ.map p).map (C.reduced D) = μ.map p := by
  intro p
  have hp : Measurable p := (C.remainder D).measurable.comp (measurable_id.sub measurable_const)
  have hg := (C.reduced_cont D).measurable
  calc
    _ = ((μ.prod (C.noise D)).map Prod.fst).map (C.reduced D ∘ p) := by
      rw [Measure.map_map hg hp,Measure.map_fst_prod,measure_univ,one_smul]
    _ = (evolveW C D β μ).map p := by
      rw [Measure.map_map (hg.comp hp) measurable_fst,evolveW,
        Measure.map_map hp (C.step_cont D β).measurable]
      apply Measure.map_congr
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (h.noise_range hS.1)] with a ha
      have he := (C.remainder_ker D).mpr (h.mod_origin hS hu β a.1 ha)
      rw [map_sub] at he
      simp only [Function.comp_apply,p,reduced_comp]
      exact (sub_eq_zero.mp he).symm
    _ = _ := congrArg (fun ν : Measure (V d) => ν.map p) hI.2.2

end Cut
end Whittle
