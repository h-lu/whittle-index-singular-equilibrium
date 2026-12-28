/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BellmanLimit

/-! # Testing unrestricted admissible paths with nonnegative extended costs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x : V d} {ρ : ControlLaw d}
    {g : V d → ℝ} {ν β θ K : ℝ}

def pathCost (ρ : ControlLaw d) (n : ℕ) (g : V d → ℝ) :=
  ∫⁻ ω, ENNReal.ofReal (g (ω n).1) ∂ρ

theorem pathCost_zero (H : C.Admissible D β x ρ) (g : V d → ℝ) :
    pathCost ρ 0 g = ENNReal.ofReal (g x) := by
  have := H.1
  calc
    _ = ∫⁻ _ : Path d, ENNReal.ofReal (g x) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [H.2.1] with ω hω
      rw [hω]
    _ = _ := by simp

def successor (C : Cut d) (D : Arm d) (p : (V d × V d) × V d) :=
  C.drift D p.1.1 p.1.2 + p.2

theorem successor_cont (C : Cut d) (D : Arm d) :
    Continuous (C.successor D) := ((C.drift_cont D).comp continuous_fst).add continuous_snd

def nextPath (C : Cut d) (D : Arm d) (n : ℕ) (p : Path d × V d) :=
  C.drift D (p.1 n).1 (p.1 n).2 + p.2

theorem nextPath_measurable (C : Cut d) (D : Arm d) (n : ℕ) :
    Measurable (C.nextPath D n) :=
  (((C.drift_cont D).measurable.comp (show Measurable (fun p : Path d × V d => p.1 n)
    from (measurable_pi_apply n).comp measurable_fst))).add measurable_snd

namespace Admissible

theorem joint (H : C.Admissible D β x ρ) (n : ℕ) :
    ρ.map (fun ω => (ω n,C.innovation D n ω)) =
      (ρ.map (fun ω => ω n)).prod (C.noise D) :=
  independent_prefix (Decision.past_measurable n) (C.innovation_measurable D n)
    (H.2.2 n).2 (measurable_pi_apply (Fin.last n))

theorem marginal (H : C.Admissible D β x ρ) (n : ℕ) :
    ρ.map (fun ω => (ω (n+1)).1) =
      ((ρ.map (fun ω => ω n)).prod (C.noise D)).map (C.successor D) := by
  rw [← H.joint n,Measure.map_map (C.successor_cont D).measurable
    ((measurable_pi_apply n).prodMk (C.innovation_measurable D n))]
  simp only [Function.comp_def,successor,innovation,add_sub_cancel]

theorem next_law (H : C.Admissible D β x ρ) (n : ℕ) :
    ρ.map (fun ω => (ω (n+1)).1) = (ρ.prod (C.noise D)).map (C.nextPath D n) := by
  have he := Measure.map_prod_map ρ (C.noise D) (measurable_pi_apply n) measurable_id
  rw [Measure.map_id] at he
  rw [H.marginal n,he,Measure.map_map (C.successor_cont D).measurable
    ((measurable_pi_apply n).prodMap measurable_id)]
  rfl

theorem expected_smooth (H : C.Admissible D β x ρ) (n : ℕ)
    (hg : ValueLip g K) (hp : ∀ x, 0 ≤ g x) :
    pathCost ρ (n+1) g =
      ∫⁻ ω, ENNReal.ofReal (C.smooth D g (C.drift D (ω n).1 (ω n).2)) ∂ρ := by
  have hm := hg.cont.measurable.ennreal_ofReal
  have hm' : Measurable (fun p => ENNReal.ofReal (g (C.nextPath D n p))) :=
    hm.comp (C.nextPath_measurable D n)
  have he := lintegral_map hm (show Measurable (fun ω : Path d => (ω (n+1)).1) from
    (measurable_pi_apply _).fst) (μ := ρ)
  rw [H.next_law n,lintegral_map hm (C.nextPath_measurable D n),
    lintegral_prod _ hm'.aemeasurable] at he
  refine he.symm.trans (lintegral_congr fun ω => ?_)
  exact (ofReal_integral_eq_lintegral_ofReal (hg.shift C D (C.drift D (ω n).1 (ω n).2))
    (ae_of_all _ fun _ => hp _)).symm

theorem expected_bell (H : C.Admissible D β x ρ) (hs : C.Strict D ν) (n : ℕ)
    (hθ : 0 ≤ θ) (hg : ValueLip g K) (hp : ∀ x, 0 ≤ g x) :
    (∫⁻ ω, ENNReal.ofReal (C.bell D ν θ g (ω n).1 (ω n).2) ∂ρ) =
      C.expectedCost D ν ρ n + ENNReal.ofReal θ * pathCost ρ (n+1) g := by
  have hm : Measurable (fun ω : Path d => ENNReal.ofReal (dot (C.cost D ν) (ω n).2)) :=
    ((dot_continuous _).measurable.comp (measurable_pi_apply n).snd).ennreal_ofReal
  have ht : Measurable (fun ω : Path d => ENNReal.ofReal
      (C.smooth D g (C.drift D (ω n).1 (ω n).2))) :=
    ((hg.smooth C D).cont.measurable.comp
      ((C.drift_cont D).measurable.comp (measurable_pi_apply n))).ennreal_ofReal
  rw [H.expected_smooth n hg hp,expectedCost,← lintegral_const_mul _ ht,← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [(H.2.2 n).1] with ω hw
  have ha : 0 ≤ C.smooth D g (C.drift D (ω n).1 (ω n).2) := integral_nonneg fun _ => hp _
  rw [bell,ENNReal.ofReal_add (hs.cost_nonneg hw.2) (mul_nonneg hθ ha),ENNReal.ofReal_mul hθ]

end Admissible
end Cut
end Whittle
