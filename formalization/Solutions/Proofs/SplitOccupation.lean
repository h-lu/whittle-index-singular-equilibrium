/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitDrift

/-! # Balancing the optimized scalar cost and carrying both terms under the original law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {ρ : PMF (Pair d)}
    {ν M r c A P : ℝ} {L : V d → ℝ}

namespace TailSplit

def coefficient (d : ℕ) (r A : ℝ) := exp (rate d)*bound d + A/(1-r)

theorem stationary (H : BranchData C D ν .optimum)
    (S : C.StableControl D ν (b.beta C.q) (C.JOpt D ν (b.beta C.q))
      (C.v D ν (b.beta C.q)) L M r)
    (hρ : D.StationaryOccupation b ρ)
    (hA : (∫ z, C.scaledResidual D ν b z ∂ρ.toMeasure) ≤ A*b.t)
    (hn : ∀ t x y z e : ℝ, 0 < t → 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ e →
      y ≤ r*x + M*(1+z) + e →
      value c t y ≤ r*value c t x + (1-r)*exp (rate d)*exp (rate d*z^2) + e/t) :
    (∫ z, value c b.t (L (C.X b z.1)) ∂ρ.toMeasure) ≤ coefficient d r A := by
  have he : (∫ z, (1-r)*value c b.t (L (C.X b z.1)) ∂ρ.toMeasure) ≤
      ∫ z, (1-r)*exp (rate d)*bound d + C.scaledResidual D ν b z / b.t ∂ρ.toMeasure := by
    apply hρ.compare_drift (fun m => value c b.t (L (C.X b m))) 1
    intro m l hf
    dsimp only
    linarith only [S.split_step H hf hn]
  rw [integral_const_mul,integral_add (integrable_const _) (hρ.onSet.integrable _),
    integral_div,integral_const,probReal_univ,one_smul] at he
  have hr := sub_pos.mpr S.lt
  apply le_of_mul_le_mul_left _ hr
  rw [coefficient,mul_add,mul_div_cancel₀ _ hr.ne',← mul_assoc]
  exact he.trans (add_le_add le_rfl ((div_le_iff₀ b.t_pos).mpr hA))

def Decomposition (C : Cut d) (b : Budget) (ρ : PMF (Pair d)) (c M : ℝ) : Prop :=
  ∃ η : Measure (Pair d × ℝ × ℝ),
    IsProbabilityMeasure η ∧ η.fst = ρ.toMeasure ∧
    (∀ᵐ z ∂η, 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧
      size (C.X b z.1.1) (C.U b z.1.1 z.1.2) ≤ z.2.1 + z.2.2) ∧
    Integrable (fun z => exp (c * z.2.1^2)) η ∧ Integrable (fun z => z.2.2) η ∧
    (∫ z, exp (c * z.2.1^2) ∂η) ≤ M ∧ (∫ z, z.2.2 ∂η) ≤ M * b.t

theorem push (C : Cut d) (hρ : D.StationaryOccupation b ρ) (f g : Pair d → ℝ)
    (hp : ∀ᵐ z ∂ρ.toMeasure, 0 ≤ f z ∧ 0 ≤ g z ∧
      size (C.X b z.1) (C.U b z.1 z.2) ≤ f z + g z)
    (hf : (∫ z, exp (c * (f z)^2) ∂ρ.toMeasure) ≤ M)
    (hg : (∫ z, g z ∂ρ.toMeasure) ≤ M * b.t) : Decomposition C b ρ c M := by
  let F := fun z => (id z,f z,g z)
  have h : Measurable (fun z => (f z,g z)) := measurable_of_countable _
  have hm : Measurable F := measurable_id.prodMk h
  have hj : Continuous (fun z : Pair d × ℝ × ℝ => exp (c * z.2.1^2)) := by fun_prop
  have hk : Continuous (fun z : Pair d × ℝ × ℝ => z.2.2) := continuous_snd.comp continuous_snd
  refine ⟨ρ.toMeasure.map F,⟨by rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩,?_,?_,?_⟩
  · unfold F
    rw [Measure.fst_map_prodMk measurable_id h,Measure.map_id]
  · have ht : Measurable (fun z : Pair d => size (C.X b z.1) (C.U b z.1 z.2)) :=
      measurable_of_countable _
    have hs : MeasurableSet {z : Pair d × ℝ × ℝ | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧
        size (C.X b z.1.1) (C.U b z.1.1 z.1.2) ≤ z.2.1+z.2.2} :=
      (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le measurable_const hk.measurable).inter
          (measurableSet_le (ht.comp measurable_fst)
            ((measurable_fst.comp measurable_snd).add hk.measurable)))
    exact (ae_map_iff hm.aemeasurable hs).mpr hp
  rw [integrable_map_measure hj.aestronglyMeasurable hm.aemeasurable,
    integrable_map_measure hk.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hj.aestronglyMeasurable,
    integral_map hm.aemeasurable hk.aestronglyMeasurable]
  exact ⟨hρ.onSet.integrable _,hρ.onSet.integrable _,hf,hg⟩

end TailSplit
end Whittle
