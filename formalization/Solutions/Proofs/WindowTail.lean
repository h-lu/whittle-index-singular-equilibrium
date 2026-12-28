/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WindowMoment

/-! # Exponentially small probability of leaving the two-cell priority rule -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {π : CountLaw d} {R c M : ℝ}

def wrongSide (C : Cut d) (b : Budget) : Set (Counts d) :=
  {m | C.U b m (wCounts b m) ≠ C.w (b.beta C.q) (C.X b m)}

theorem Cut.Singular.wrong_side (h : C.Singular D) (hS : D.Standard) :
    ∃ r : ℝ, 0 < r ∧ ∀ R b, window C.q R b → ∀ m, ValidCounts b m → m ∈ wrongSide C b →
      r ≤ b.t * (‖C.X b m‖+R) := by
  obtain ⟨r,hr,H⟩ := h.band hS
  refine ⟨r,hr,?_⟩
  intro R b hw m hm he
  have hl := mul_le_mul_of_nonneg_left (show |b.beta C.q| ≤ R from hw) b.t_pos.le
  rw [b.t_abs] at hl
  rw [mul_add,C.t_norm]
  by_contra! ht
  obtain ⟨ha,hb⟩ := H b.alpha (proportions b m) (by linarith)
  exact he (h.U_priority hm ha.le hb.le)

theorem Cut.Singular.window_tail (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hR : 0 < R) :
    ∃ c M, 0 < c ∧ 0 < M ∧ ∀ b : Budget, window C.q R b → ∀ π, D.StationaryW b π →
      SquareTail (C.scaledLaw b π) c M ∧
      π.toMeasure.real (wrongSide C b) ≤ M * exp (-c * b.N) := by
  obtain ⟨r,hr,he⟩ := h.wrong_side hS
  obtain ⟨c,M,hc,hM,hm⟩ := h.window_moment hS hu hR
  let a := min c (c*r^2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,M,ha,hM,?_⟩
  intro b hw π H
  have hb := hm b hw π H
  let g := fun m => windowWeight c R (C.X b m)
  have hi := H.onSet.integrable g
  constructor
  · obtain ⟨hu,ht⟩ := H.scaled_int C (windowWeight_cont d c R).measurable
    refine square_major hu (ht.trans_le hb) (ae_of_all _ fun x => exp_le_exp.mpr ?_)
    exact mul_le_mul (show a ≤ c from min_le_left _ _)
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hR.le) 2)
      (sq_nonneg _) hc.le
  · have hs : MeasurableSet (wrongSide C b) := (Set.to_countable _).measurableSet
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    let f := (wrongSide C b).indicator (fun _ => exp (a*b.N))
    have ht : f ≤ᵐ[π.toMeasure] g := by
      filter_upwards [H.onSet.ae] with m hm
      unfold f
      by_cases hy : m ∈ wrongSide C b
      · rw [Set.indicator_of_mem hy]
        apply exp_le_exp.mpr
        have hq := pow_le_pow_left₀ hr.le (he R b hw m (mem_countSet.mp hm) hy) 2
        rw [mul_pow,b.t_sq,inv_mul_eq_div,le_div_iff₀ b.N_real] at hq
        exact (mul_le_mul_of_nonneg_right (show a ≤ c*r^2 from min_le_right _ _) b.N_real.le).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq hc.le)
      · rw [Set.indicator_of_notMem hy]
        exact (exp_pos _).le
    have hk := (integral_mono_ae (H.onSet.integrable f) hi ht).trans hb
    unfold f at hk
    rwa [integral_indicator_const _ hs,smul_eq_mul] at hk

end Whittle
