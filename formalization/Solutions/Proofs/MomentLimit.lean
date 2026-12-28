/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TruncatedTests

/-! # Convergence of all positive absolute moments, including noninteger powers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_le_exp)
variable {d : ℕ} {P : ℕ → Measure (V d)} {μ : Measure (V d)} {c M r : ℝ}

theorem rpow_exp_sq (hc : 0 < c) (hr : 0 ≤ r) (x : ℝ) (hx : 0 ≤ x) :
    (x ^ r)^2 ≤ exp (r^2/c) * exp (c*x^2) := by
  have hl : Real.log x ≤ x := by
    rcases hx.eq_or_lt with h|h
    · rw [← h,Real.log_zero]
    · linarith [Real.log_le_sub_one_of_pos h]
  have hq : x*r + x*r ≤ r^2/c + c*x^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hc]
    nlinarith [sq_nonneg (r-c*x)]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_rpow_le_exp_log_mul _ _) 2).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add]
  exact exp_le_exp.mpr ((add_le_add (mul_le_mul_of_nonneg_right hl hr)
    (mul_le_mul_of_nonneg_right hl hr)).trans hq)

theorem Support.SquareTail.rpow_sq (h : SquareTail μ c M) (hc : 0 < c) (hr : 0 < r) :
    Integrable (fun x => (‖x‖ ^ r)^2) μ ∧
      ∫ x, (‖x‖ ^ r)^2 ∂μ ≤ exp (r^2/c) * M := by
  have hi := h.1.const_mul (exp (r^2/c))
  have hn := ae_of_all μ fun x => sq_nonneg (‖x‖ ^ r)
  have hb := ae_of_all μ fun x => rpow_exp_sq hc hr.le ‖x‖ (norm_nonneg _)
  have ht := hi.mono_nonneg
    (((Real.continuous_rpow_const hr.le).comp continuous_norm).pow 2).aestronglyMeasurable hn hb
  refine ⟨ht,(integral_mono_ae ht hi hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le

theorem Support.SquareTail.rpow [IsFiniteMeasure μ]
    (h : SquareTail μ c M) (hc : 0 < c) (hr : 0 < r) : Integrable (fun x => ‖x‖ ^ r) μ :=
  int_of_square ((Real.continuous_rpow_const hr.le).comp continuous_norm) (h.rpow_sq hc hr).1

theorem WeakL.moments (h : WeakL P μ) (hc : 0 < c) (hM : 0 ≤ M)
    (hs : ∀ i, SquareTail (P i) c M) : LawLimit P μ := by
  have := h.1
  have hp := h.2.1
  refine ⟨h.1,hp,h.2.2,?_⟩
  intro r hr
  exact ⟨(h.square hM hs).rpow hc hr,fun i => (hs i).rpow hc hr,
    h.integral_of_square ((Real.continuous_rpow_const hr.le).comp continuous_norm)
      (fun i => ((hs i).rpow_sq hc hr).1) (fun i => ((hs i).rpow_sq hc hr).2)⟩

theorem weak_identify (hp : ∀ n, IsProbabilityMeasure (P n)) (hm : IsProbabilityMeasure μ)
    (hc : 0 < c) (hM : 0 ≤ M) (hs : ∀ i, SquareTail (P i) c M)
    (he : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ν, WeakL (P ∘ φ) ν → ν = μ) :
    LawLimit P μ := by
  refine WeakL.moments (WeakL.of_subseq hp hm ?_) hc hM hs
  intro φ hφ
  obtain ⟨ψ,ν,hψ,hw⟩ := square_subseq (P := P ∘ φ) (fun _ => hp _) hc (fun _ => hs _)
  have ht := he (φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) ν hw
  exact ⟨ψ,ht ▸ hw⟩

end Whittle
