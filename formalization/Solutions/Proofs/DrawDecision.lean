/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DecisionHistory

/-! # A fresh innovation followed by an arbitrary decision kernel -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Decision
variable {A H X U : Type*} [MeasurableSpace A] [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace U] [Add X] [MeasurableAdd₂ X] {f : A → H} {g : H → X}

def draw (hf : Measurable f) (hg : Measurable g) (ν : Measure X)
    (κ : Kernel (H × X) U) : Kernel A (X × U) :=
  (Kernel.deterministic Prod.snd measurable_snd ×ₖ κ) ∘ₖ
    (Kernel.deterministic (fun b : H × X => (b.1,g b.1 + b.2))
      (measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)) ∘ₖ
    (Kernel.deterministic f hf ×ₖ Kernel.const A ν))

instance draw_markov (hf : Measurable f) (hg : Measurable g)
    (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel (H × X) U) [IsMarkovKernel κ] :
    IsMarkovKernel (draw hf hg ν κ) := by unfold draw; infer_instance

theorem draw_joint (hf : Measurable f) (hg : Measurable g) (P : Measure A) [IsProbabilityMeasure P]
    (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel (H × X) U) [IsMarkovKernel κ] :
    (P ⊗ₘ draw hf hg ν κ).map (fun p => ((f p.1,p.2.1),p.2.2)) =
      ((P.map f).prod ν).map (fun b => (b.1,g b.1+b.2)) ⊗ₘ κ := by
  have hm : Measurable (fun b : H × X => (b.1,g b.1 + b.2)) :=
    measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
  apply Measure.ext_of_lintegral
  intro F hF
  let B := fun b : H × X => ∫⁻ u, F (b,u) ∂κ b
  have hB : Measurable B := Measurable.lintegral_kernel_prod_right (f := fun b u => F (b,u)) hF
  have hC : Measurable (fun h => ∫⁻ z, B (h,g h+z) ∂ν) :=
    Measurable.lintegral_prod_right (f := fun h z => B (h,g h+z)) (hB.comp hm)
  have ht : Measurable (fun a : A × (X × U) => ((f a.1,a.2.1),a.2.2)) := by fun_prop
  have ht' : Measurable (fun a : A × (X × U) => F ((f a.1,a.2.1),a.2.2)) := hF.comp ht
  have hm' : Measurable (fun b : H × X => B (b.1,g b.1+b.2)) := hB.comp hm
  rw [lintegral_map hF ht,Measure.lintegral_compProd ht',
    Measure.lintegral_compProd hF,lintegral_map hB hm,lintegral_prod _ hm'.aemeasurable,
    lintegral_map hC hf]
  apply lintegral_congr
  intro a
  let F' := fun b : X × U => F ((f a,b.1),b.2)
  have hF' : Measurable F' := hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let K : Kernel (H × X) (X × U) := Kernel.deterministic Prod.snd measurable_snd ×ₖ κ
  have hK : Measurable (fun s => ∫⁻ b, F' b ∂K s) :=
    Measurable.lintegral_kernel (κ := K) hF'
  unfold draw
  erw [Kernel.lintegral_comp _ _ _ hF',Kernel.lintegral_comp _ _ _ hK,
    Kernel.prod_apply,Kernel.deterministic_apply,Kernel.const_apply,Measure.dirac_prod]
  have hK' : Measurable (fun s : H × X =>
      ∫⁻ c, ∫⁻ b, F' b ∂K c ∂Kernel.deterministic (fun b => (b.1,g b.1 + b.2)) hm s) :=
    Measurable.lintegral_kernel hK
  erw [lintegral_map hK' (measurable_const.prodMk measurable_id)]
  apply lintegral_congr
  intro z
  erw [Kernel.deterministic_apply,lintegral_dirac' _ hK,
    Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod,
    lintegral_map hF' (measurable_const.prodMk measurable_id)]
  rfl

omit [Add X] [MeasurableAdd₂ X] in
theorem initial_joint (h : H) (x : X) (κ : Kernel (H × X) U) [IsMarkovKernel κ] :
    (κ (h,x)).map (fun u => ((h,x),u)) = Measure.dirac (h,x) ⊗ₘ κ := by
  ext s hs
  rw [Measure.compProd_apply hs,lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
    Measure.map_apply (f := fun u => ((h,x),u)) (by fun_prop) hs]

end Decision
end Whittle
