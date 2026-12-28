/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScaledInnovations

/-! # Stable state bounds averaged under every stationary count occupation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {ρ : PMF (Pair d)} {B : ℝ}

namespace Arm.StationaryOccupation
variable (H : D.StationaryOccupation b ρ)
include H

theorem feasible : ∀ᵐ z ∂ρ.toMeasure, Feasible b z.1 z.2 :=
  H.onSet.ae.mono fun _ hz => mem_pairSet.mp hz

theorem compare_drift (V : Counts d → ℝ) (c : ℝ) {f g : Pair d → ℝ}
    (he : ∀ m l, Feasible b m l →
      f (m,l) + c*(countNext D b V (m,l) - V m) ≤ g (m,l)) :
    (∫ z, f z ∂ρ.toMeasure) ≤ ∫ z, g z ∂ρ.toMeasure := by
  have ha : ∫ z, V z.1 ∂ρ.toMeasure = ∫ z, countNext D b V z ∂ρ.toMeasure := by
    rw [H.onSet.real,H.onSet.real,H.test]
  have hh : (∫ z, f z + c*(countNext D b V z - V z.1) ∂ρ.toMeasure) ≤
      ∫ z, g z ∂ρ.toMeasure :=
    integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
      (H.feasible.mono fun z => he z.1 z.2)
  rw [integral_add (H.onSet.integrable f) (H.onSet.integrable _),integral_const_mul,
    integral_sub (H.onSet.integrable _) (H.onSet.integrable _),ha,sub_self,mul_zero,add_zero] at hh
  exact hh

end Arm.StationaryOccupation

theorem Cut.Stable.count_step (H : C.Stable D B) (h : C.Singular D) (hD : D.Stochastic)
    (hf : Feasible b m l) :
    countNext D b (fun m => stableNorm C D (C.X b m)) (m,l) + ‖C.X b m‖ ≤
      stableNorm C D (C.X b m) + B*l1 (C.U b m l) + B*meanBound d := by
  have ha := Trial.xi_centered h hD hf
  have := ha.1
  let μ := xiLaw C D b m l
  let x := C.X b m
  let u := C.U b m l
  let g := fun z => stableNorm C D (C.drift D x u + z)
  let A := stableNorm C D x + B*l1 u
  have hi (f : V d → ℝ) : Integrable f μ := atoms.integrable _ _ _
  have he : (∫ z, g z + ‖x‖ ∂μ) ≤ ∫ z, A + B*‖z‖ ∂μ :=
    integral_mono_ae (hi _) (hi _) (ha.2.1.mono fun _ hz => H.noisy hD (h.X_mem hf.1) u hz)
  have : IsProbabilityMeasure μ := ha.1
  rw [integral_add (hi _) (hi _),integral_add (hi _) (hi _),integral_const_mul,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at he
  rw [Trial.next_test C hD hf]
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Trial.xi_mean h hD hf)
    (zero_le_one.trans H.one)) _)

theorem Cut.Stable.occupation (H : C.Stable D B) (h : C.Singular D) (hD : D.Stochastic)
    (hρ : D.StationaryOccupation b ρ) :
    (∫ z, ‖C.X b z.1‖ ∂ρ.toMeasure) ≤
      B * (meanBound d + ∫ z, l1 (C.U b z.1 z.2) ∂ρ.toMeasure) := by
  have he : (∫ z, ‖C.X b z.1‖ ∂ρ.toMeasure) ≤
      ∫ z, B*(meanBound d + l1 (C.U b z.1 z.2)) ∂ρ.toMeasure := by
    apply hρ.compare_drift (fun m => stableNorm C D (C.X b m)) 1
    intro m l hf
    dsimp only
    linarith only [H.count_step h hD hf]
  rwa [integral_const_mul,integral_add (integrable_const _) (hρ.onSet.integrable _),
    integral_const,probReal_univ,one_smul] at he

theorem Cut.Stable.size_occupation (H : C.Stable D B) (h : C.Singular D) (hD : D.Stochastic)
    (hρ : D.StationaryOccupation b ρ) :
    (∫ z, size (C.X b z.1) (C.U b z.1 z.2) ∂ρ.toMeasure) ≤
      1 + B*meanBound d + (1+B)*(∫ z, l1 (C.U b z.1 z.2) ∂ρ.toMeasure) := by
  have he : (∫ z, ‖C.U b z.1 z.2‖ ∂ρ.toMeasure) ≤
      ∫ z, l1 (C.U b z.1 z.2) ∂ρ.toMeasure :=
    integral_mono (hρ.onSet.integrable _) (hρ.onSet.integrable _) (fun _ => norm_le_l1 _)
  rw [show (fun z : Pair d => size (C.X b z.1) (C.U b z.1 z.2)) =
    (fun z => 1 + ‖C.X b z.1‖ + ‖C.U b z.1 z.2‖) from rfl,
    integral_add (hρ.onSet.integrable _) (hρ.onSet.integrable _),
    integral_add (integrable_const _) (hρ.onSet.integrable _),
    integral_const,probReal_univ,one_smul]
  linarith only [he,H.occupation h hD hρ]

end Whittle
