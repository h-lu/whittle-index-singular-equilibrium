/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LinearSelector

/-! # A fixed continuous image survives averaging and weak limits -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {P : ℕ → Measure E} {μ : Measure E} {ρ : Measure F}
    {f : E → F} {φ : ℕ → ℕ}

theorem WeakL.fixed_mean (hw : WeakL (meanLaw P ∘ φ) μ)
    [IsProbabilityMeasure ρ] (hf : Continuous f) (he : ∀ n, (P n).map f = ρ) :
    μ.map f = ρ := by
  have ha (n) : (meanLaw P n).map f = ρ := by
    ext s hs
    have hit (i) : P i (f ⁻¹' s) = ρ s := by
      rw [← Measure.map_apply hf.measurable hs,he]
    rw [Measure.map_apply hf.measurable hs,meanLaw,smul_apply,smul_eq_mul,_root_.sum_apply]
    simp only [hit,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [← mul_assoc,ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]
  have hm := hw.map hf
  simp only [Function.comp_apply,ha] at hm
  exact hm.unique (WeakL.const _)

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d}
    {Q : ℕ → Measure (V d × V d)} {η : Measure (V d × V d)}

theorem balance_limit (hp : ∀ n, IsProbabilityMeasure (Q n))
    (he : ∀ n, ((Q n).prod (C.noise D)).map (C.successor D) = (Q (n+1)).fst)
    (hφ : StrictMono φ) (hw : WeakL (meanLaw Q ∘ φ) η) :
    (η.prod (C.noise D)).map (C.successor D) = η.fst := by
  have := hw.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hb (x) : |f x| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  have hc := C.after_cont D f.continuous hb
  have ha := C.after_bdd D hb
  have hj : Continuous (fun p : V d × V d => f p.1) := f.continuous.comp continuous_fst
  have hl (p : V d × V d) : |f p.1| ≤ ‖f‖ := hb _
  have hs (i) : (∫ p, C.after D f p ∂Q i) = ∫ p, f p.1 ∂Q (i+1) := by
    rw [← C.after_integral D f.continuous hb,he,Measure.fst,
      integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have ht := meanLaw_balance (fun _ => bounded_int hj hl) (fun _ => bounded_int hc ha)
    hs (fun _ => int_bound hl)
  rw [C.after_integral D f.continuous hb,Measure.fst,
    integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hw.2.2 _ hc ⟨_,ha⟩).sub (hw.2.2 _ hj ⟨_,hl⟩)) (ht.comp hφ.tendsto_atTop))

end Cut
end Whittle
