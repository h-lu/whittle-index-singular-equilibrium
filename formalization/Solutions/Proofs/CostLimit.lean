/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PriorityLimit
public import Solutions.Proofs.RegularTest

/-! # Convergence of mean costs under a changing parameter -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {P : ℕ → Measure (V d)} {μ : Measure (V d)}
    {z : ℕ → ℝ} {β K : ℝ} {C : Cut d} {D : Arm d}

theorem LawLimit.weak (h : LawLimit P μ) : WeakL P μ := ⟨h.1,h.2.1,h.2.2.1⟩

theorem LawLimit.bound (h : LawLimit P μ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, SqBound (P n) id (L^2) := by
  obtain ⟨_,hi,ht⟩ := h.2.2.2 2 (by norm_num)
  simp only [Real.rpow_two] at hi ht
  obtain ⟨A,hA⟩ := ht.bddAbove_range
  have ha : 0 ≤ A := (integral_nonneg (μ := P 0) (fun x => sq_nonneg ‖x‖)).trans
    (hA (Set.mem_range_self 0))
  refine ⟨Real.sqrt A,Real.sqrt_nonneg _,?_⟩
  intro n
  rw [Real.sq_sqrt ha]
  exact ⟨hi n,hA (Set.mem_range_self n)⟩

theorem TestLip.convergence {g : ℝ → V d → ℝ} (hg : TestLip g K)
    (h : LawLimit P μ) (hz : Tendsto z atTop (𝓝 β)) :
    Tendsto (fun n => ∫ x, g (z n) x ∂P n) atTop (𝓝 (∫ x, g β x ∂μ)) := by
  obtain ⟨L,hL,hl⟩ := h.bound
  have hp := hg.pos
  have hP := h.2.1
  have hb (n) : SqBound (P n) (g β) ((2*(|g β 0|+K*L))^2) := by
    apply (hl n).affine hL (hg.continuous β).aestronglyMeasurable (abs_nonneg _) hp
    intro x
    rw [Real.norm_eq_abs,id_eq]
    have he := hg.fixed β x 0
    rw [sub_zero] at he
    have ht := abs_add_le (g β x - g β 0) (g β 0)
    rw [sub_add_cancel] at ht
    linarith
  simp only [SqBound,Real.norm_eq_abs,sq_abs] at hb
  have ht := h.weak.integral_of_square (hg.continuous β) (fun n => (hb n).1)
    (fun n => (hb n).2)
  have hv : Tendsto (fun n => (∫ x, g (z n) x ∂P n) - ∫ x, g β x ∂P n) atTop (𝓝 0) := by
    have he := ((hz.sub_const β).abs).const_mul K
    rw [sub_self,abs_zero,mul_zero] at he
    apply small_difference he
    refine Eventually.of_forall fun n => ?_
    have hi : Integrable (fun x => ‖x‖) (P n) := by
      simpa only [Real.rpow_one] using (h.2.2.2 1 one_pos).2.1 n
    rw [← integral_sub (hg.int hi _) (hg.int hi _)]
    apply int_bound
    intro x
    simpa only [sub_self,norm_zero,zero_add] using hg.bound (z n) β x x
  simpa only [sub_add_cancel,zero_add] using hv.add ht

theorem Cut.Singular.continuous_JW (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (ν : ℝ) : Continuous (C.JW D ν) := by
  apply continuous_iff_seqContinuous.mpr
  intro z β hz
  obtain ⟨K,hk⟩ := C.wCost_lip D ν
  exact hk.convergence (h.mu_cont hS hu hz) hz

theorem Cut.k_cont (C : Cut d) (D : Arm d) (ν : ℝ) : Continuous (C.k D ν) := by
  unfold k
  fun_prop

theorem Cut.Singular.lead_cont (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (ν : ℝ) : Continuous (C.leadW D ν) :=
  (h.continuous_JW hS hu ν).sub (C.k_cont D ν)

end Whittle
