/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExponentialDrift

/-! # Uniform exponential moments of all laws started from zero -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {μ : Measure (V d)} {c M : ℝ}

def sqWeight (c : ℝ) (x : V d) := exp (c * ‖x‖^2)

theorem sqWeight_pos (c : ℝ) (x : V d) : 0 < sqWeight c x := exp_pos _

theorem sqWeight_cont (d : ℕ) (c : ℝ) : Continuous (sqWeight (d := d) c) := by
  unfold sqWeight
  fun_prop

theorem square_major {g : V d → ℝ} (hi : Integrable g μ) (hm : ∫ x, g x ∂μ ≤ M)
    (hb : ∀ᵐ x ∂μ, sqWeight c x ≤ g x) : SquareTail μ c M := by
  have he := hi.mono_nonneg (sqWeight_cont d c).aestronglyMeasurable
    (ae_of_all _ fun x => (sqWeight_pos c x).le) hb
  exact ⟨he,(integral_mono_ae he hi hb).trans hm⟩

theorem Cut.trans_zero (C : Cut d) (D : Arm d) (β : ℝ) (x : V d) :
    C.trans D β 0 x = Measure.dirac x := rfl

theorem Cut.trans_next (C : Cut d) (D : Arm d) (β : ℝ) (x : V d) (n : ℕ) :
    C.trans D β (n+1) x = evolveW C D β (C.trans D β n x) :=
  Function.iterate_succ_apply' _ _ _

theorem Cut.Singular.trans_mem (h : C.Singular D) (hD : D.Stochastic)
    (β : ℝ) (n : ℕ) {x : V d} (hx : x ∈ tangent d) :
    carriedBy (tangent d) (C.trans D β n x) :=
  h.iterate_mem hD (show carriedBy (tangent d) (Measure.dirac x) from
    (ae_dirac_iff (tangent d).isClosed_of_finiteDimensional.measurableSet).mpr hx) β n

theorem Cut.Singular.trans_square (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (R : ℝ) : ∃ c M, 0 < c ∧ 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
      ∀ n, SquareTail (C.trans D β n 0) c M := by
  obtain ⟨k,L,P,a,hg⟩ := h.gauge hS hu
  obtain ⟨b,φ,hb,hφ,hd⟩ := hg.exponential R
  let Q := fun x => exp (b * (C.gauge D k x)^2)
  have hc : Continuous Q :=
    (continuous_const.mul ((C.gauge_cont D k).pow 2)).rexp
  let A := max 1 (∫ z, φ z ∂C.noise D)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨b,A,hb,zero_lt_one.trans_le hA,?_⟩
  intro β hβ n
  have ht : Integrable Q (C.trans D β n 0) ∧ (∫ x, Q x ∂C.trans D β n 0) ≤ A := by
    induction n with
    | zero =>
      rw [trans_zero,integral_dirac]
      exact ⟨integrable_dirac eNorm_lt_top,by simpa [Q,gauge_zero] using hA⟩
    | succ n ih =>
      have he := evolve_drift (h.trans_mem hS.1 β n (Submodule.zero_mem _))
        hc (fun x => (exp_pos _).le) ih.1 hφ (a := a) (β := β) (fun x hx => hd x hx β hβ)
      rw [trans_next]
      refine ⟨he.1,he.2.trans ?_⟩
      exact (add_le_add (mul_le_mul_of_nonneg_left ih.2 hg.nonneg)
        (mul_le_mul_of_nonneg_left (show (∫ z, φ z ∂C.noise D) ≤ A from le_max_right _ _)
          (sub_nonneg.mpr hg.lt.le))).trans_eq (by ring)
  exact square_major ht.1 ht.2 (ae_of_all _ fun x => exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg.lower x) 2) hb.le))

end Whittle
