/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianRange

/-! # The noise law, its range and identity (4.12) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {D : Arm d} {C : Cut d}

namespace Cut

instance noise_gaussian (C : Cut d) (D : Arm d) : IsGaussian (C.noise D) := by
  unfold noise
  infer_instance

theorem Singular.centered (h : C.Singular D) (hD : D.Stochastic) :
    centeredCov (C.noise D) (C.cov D) :=
  gaussian_centered (h.cov_psd hD) (C.cov_mem hD)

theorem Singular.noise_range (h : C.Singular D) (hD : D.Stochastic) :
    carriedBy (LinearMap.range (linear (C.cov D))) (C.noise D) :=
  gaussian_range (h.cov_psd hD)

end Cut

theorem Proofs.gramian : GramianGoal := by
  intro d D C hS h
  exact ⟨h.cov_psd hS.1,inferInstance,h.centered hS.1,h.noise_range hS.1,
    gaussian_ball (h.cov_psd hS.1),h.gramian_eq,h.gramian_sum hS,h.sigma_H,
    h.first_observation hS⟩

end Whittle
