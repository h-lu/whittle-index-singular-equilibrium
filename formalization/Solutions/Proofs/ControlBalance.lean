/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ClosedOccupations
public import Solutions.Proofs.OptimalEquation

/-! # Balance of state and action occupations along admissible controls -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x : V d} {ρ : ControlLaw d}
    {μ : Measure (V d × V d)} {g : V d → ℝ} {β L : ℝ}

def pairLaw (ρ : ControlLaw d) (n : ℕ) := ρ.map (fun ω => ω n)

instance pairLaw_prob [IsProbabilityMeasure ρ] (n) : IsProbabilityMeasure (pairLaw ρ n) :=
  ⟨by rw [pairLaw,Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

def after (C : Cut d) (D : Arm d) (g : V d → ℝ) (z : V d × V d) :=
  C.smooth D g (C.drift D z.1 z.2)

theorem after_cont (C : Cut d) (D : Arm d) (hg : Continuous g) (hb : ∀ x, |g x| ≤ L) :
    Continuous (C.after D g) := by
  refine continuous_of_dominated (bound := fun _ => L) (μ := C.noise D)
    (F := fun p : V d × V d => fun x => g (C.drift D p.1 p.2 + x)) ?_ ?_ (integrable_const _) ?_
  · intro q
    exact (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _
  · exact ae_of_all _ fun x => hg.comp ((C.drift_cont D).add continuous_const)

theorem after_bdd (C : Cut d) (D : Arm d) (hb : ∀ x, |g x| ≤ L) (z) :
    |C.after D g z| ≤ L := int_bound fun _ => hb _

theorem after_integral [IsProbabilityMeasure μ] (C : Cut d) (D : Arm d)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ L) :
    (∫ z, g z ∂(μ.prod (C.noise D)).map (C.successor D)) = ∫ p, C.after D g p ∂μ := by
  rw [integral_map (C.successor_cont D).measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_prod _ (bounded_int (hg.comp (C.successor_cont D)) fun _ => hb _)

theorem Admissible.after_step (ha : C.Admissible D β x ρ) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ L) (n : ℕ) :
    (∫ p, C.after D g p ∂pairLaw ρ n) = ∫ p, g p.1 ∂pairLaw ρ (n+1) := by
  have := ha.1
  rw [← C.after_integral D hg hb]
  change (∫ z, g z ∂((ρ.map (fun ω => ω n)).prod (C.noise D)).map (C.successor D)) = _
  rw [← ha.marginal n,pairLaw,integral_map (show Measurable (fun ω : Path d =>
      (ω (n+1)).1) from measurable_fst.comp (measurable_pi_apply _)).aemeasurable hg.aestronglyMeasurable,
    integral_map (measurable_pi_apply _).aemeasurable
      (show Continuous (fun p : V d × V d => g p.1) from hg.comp continuous_fst).aestronglyMeasurable]

theorem Admissible.balance (ha : C.Admissible D β x ρ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : WeakL (meanLaw (pairLaw ρ) ∘ φ) μ) :
    (μ.prod (C.noise D)).map (C.successor D) = μ.fst := by
  have := ha.1
  have := hw.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hb (x) : |f x| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  have hc := C.after_cont D f.continuous hb
  have he := C.after_bdd D hb
  have hj : Continuous (fun p : V d × V d => f p.1) := f.continuous.comp continuous_fst
  have hl (p : V d × V d) : |f p.1| ≤ ‖f‖ := hb _
  have ht := meanLaw_balance (fun _ => bounded_int hj hl) (fun _ => bounded_int hc he)
    (ha.after_step f.continuous hb) (fun _ => int_bound hl)
  rw [C.after_integral D f.continuous hb,Measure.fst,
    integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hw.2.2 _ hc ⟨_,he⟩).sub (hw.2.2 _ hj ⟨_,hl⟩)) (ht.comp hφ.tendsto_atTop))

end Cut
end Whittle
