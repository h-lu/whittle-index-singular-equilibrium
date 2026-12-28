/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PathIntegrability

/-! # Integrating and telescoping the average-control equation along paths -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ρ : ControlLaw d} {g : V d → ℝ}
    {x : V d} {ν β K J : ℝ}

def meanState (ρ : ControlLaw d) (g : V d → ℝ) (n : ℕ) := ∫ ω, g (ω n).1 ∂ρ
def totals (C : Cut d) (D : Arm d) (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) :=
  ∑ k ∈ range n, C.stage D ν ρ k

theorem Admissible.mean_zero (H : C.Admissible D β x ρ) (g : V d → ℝ) : meanState ρ g 0 = g x := by
  have := H.1
  calc
    _ = ∫ _ : Path d, g x ∂ρ := integral_congr_ae (H.2.1.mono fun _ he => congrArg g he)
    _ = _ := by simp

theorem Admissible.totals_mono (H : C.Admissible D β x ρ) (hs : C.Strict D ν) :
    Monotone (C.totals D ν ρ) :=
  monotone_nat_of_le_succ fun n => by
    rw [totals,totals,sum_range_succ]
    exact le_add_of_nonneg_right (H.stage_nonneg hs _)

theorem Admissible.mean_congr (H : C.Admissible D β x ρ) {f : V d → ℝ}
    (he : Set.EqOn g f (tangent d)) (n : ℕ) : meanState ρ g n = meanState ρ f n :=
  integral_congr_ae ((H.2.2 n).1.mono fun _ hm => he hm.1)

def Minimizing (C : Cut d) (D : Arm d) (ν J : ℝ) (g : V d → ℝ) (ρ : ControlLaw d) :=
  ∀ n : ℕ, ∀ᵐ ω ∂ρ, C.bell D ν 1 g (ω n).1 (ω n).2 = J+g (ω n).1

namespace Moments
variable (H : C.Moments D β x ρ)
include H

theorem test (hg : ValueLip g K) (n : ℕ) : Integrable (fun ω => g (ω n).1) ρ := by
  have := H.law.1
  exact hg.comp_int (measurable_pi_apply _).fst (H.states n).norm

theorem output (hg : ValueLip g K) (n : ℕ) :
    Integrable (fun ω => C.smooth D g (C.drift D (ω n).1 (ω n).2)) ρ := by
  have := H.law.1
  exact (hg.smooth C D).comp_int
    ((C.drift_cont D).measurable.comp (measurable_pi_apply n)) (drift_int C D (H.states n) (H.actions n)).norm

theorem next_mean (hg : ValueLip g K) (n : ℕ) :
    meanState ρ g (n+1) = ∫ ω, C.smooth D g (C.drift D (ω n).1 (ω n).2) ∂ρ := by
  have := H.law.1
  have he := H.law.next_law n
  have hm := (measurable_pi_apply (n+1) (X := fun _ : ℕ => V d × V d)).fst
  have hi : Integrable g (ρ.map (fun ω => (ω (n+1)).1)) :=
    (integrable_map_measure hg.cont.aestronglyMeasurable hm.aemeasurable).mpr (H.test hg _)
  rw [he,integrable_map_measure hg.cont.aestronglyMeasurable (C.nextPath_measurable D n).aemeasurable] at hi
  rw [meanState,← integral_map hm.aemeasurable hg.cont.aestronglyMeasurable,
    he,integral_map (C.nextPath_measurable D n).aemeasurable hg.cont.aestronglyMeasurable]
  exact integral_prod _ hi

theorem bell_integral (hg : ValueLip g K) (ν : ℝ) (n : ℕ) :
    Integrable (fun ω => C.bell D ν 1 g (ω n).1 (ω n).2) ρ ∧
    (∫ ω, C.bell D ν 1 g (ω n).1 (ω n).2 ∂ρ) = C.stage D ν ρ n + meanState ρ g (n+1) := by
  simp only [bell,one_mul]
  exact ⟨(H.cost_int _ n).add (H.output hg n),
    (integral_add (H.cost_int _ n) (H.output hg n)).trans (by rw [H.next_mean hg]; rfl)⟩

theorem lower (Hn : C.Normalized D ν β 1 K J g) (n : ℕ) :
    n*J + g x ≤ C.totals D ν ρ n + meanState ρ g n := by
  have := H.law.1
  induction n with
  | zero => simp [totals,H.law.mean_zero]
  | succ n ih =>
    obtain ⟨hi,he⟩ := H.bell_integral Hn.lip ν n
    have hb : (∫ ω, J + g (ω n).1 ∂ρ) ≤ C.stage D ν ρ n + meanState ρ g (n+1) := by
      rw [← he]
      exact integral_mono_ae ((integrable_const _).add (H.test Hn.lip _)) hi
        ((H.law.2.2 n).1.mono fun _ hω => Hn.equation.le hω.1 hω.2)
    rw [integral_add (integrable_const _) (H.test Hn.lip n),integral_const,probReal_univ,
      one_smul] at hb
    rw [Nat.cast_succ,totals,sum_range_succ]
    unfold totals meanState at *
    linarith only [hb,ih]

theorem exact_cost (Hn : C.Normalized D ν β 1 K J g) (hm : C.Minimizing D ν J g ρ) (n : ℕ) :
    n*J + g x = C.totals D ν ρ n + meanState ρ g n := by
  have := H.law.1
  induction n with
  | zero => simp [totals,H.law.mean_zero]
  | succ n ih =>
    have hb := (H.bell_integral Hn.lip ν n).2
    rw [integral_congr_ae (show (fun ω => C.bell D ν 1 g (ω n).1 (ω n).2) =ᵐ[ρ]
      (fun ω => J+g (ω n).1) from hm n),integral_add (integrable_const _) (H.test Hn.lip n),
      integral_const,probReal_univ,one_smul] at hb
    rw [Nat.cast_succ,totals,sum_range_succ]
    unfold totals meanState at *
    linarith only [hb,ih]

end Moments
end Cut
end Whittle
