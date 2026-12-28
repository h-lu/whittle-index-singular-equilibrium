/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LeadSign

/-! # From convergent quota sequences to uniform estimates over integers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {L : Quantity d} {a : ℝ → ℝ} {β q R r : ℝ} {B : ℕ → Budget}

theorem Approaches.alpha (hb : Approaches q β B) :
    Tendsto (fun n => (B n).alpha) atTop (𝓝 q) := by
  have ht := ((Budget.t_tendsto hb.1).mul hb.2).const_add q
  simp only [zero_mul,add_zero,← Budget.alpha_eq] at ht
  exact ht

theorem window_of_sequences (q R : ℝ) {P : Budget → Prop}
    (he : ∀ β (B : ℕ → Budget), Approaches q β B → ∀ᶠ n in atTop, P (B n)) :
    ∃ n₀ : ℕ, ∀ b, n₀ ≤ b.N → window q R b → P b := by
  by_contra! hn
  choose B hB hw hp using hn
  have ht : Tendsto (fun i => (B i).N) atTop atTop := tendsto_atTop_mono hB tendsto_id
  obtain ⟨β,_,φ,hφ,hβ⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
    (x := fun n => (B n).beta q) (fun i => abs_le.mp (hw i))
  obtain ⟨i,hi⟩ := (he β (B ∘ φ) ⟨ht.comp hφ.tendsto_atTop,hβ⟩).exists
  exact hp (φ i) hi

theorem window_local (q R : ℝ) (hr : 0 < r) :
    ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window q R b → |b.alpha-q| < r := by
  apply window_of_sequences q R
  intro β B hb
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hb.alpha r hr

theorem Budget.scaled_error (b : Budget) (x y : ℝ) :
    |x - b.t*y| = |x/b.t - y| * b.t := by
  conv_rhs => rw [← abs_of_pos b.t_pos,← abs_mul,sub_mul,abs_of_pos b.t_pos,div_mul_cancel₀ _ b.t_pos.ne']
  rw [mul_comm b.t y]

theorem first_of_sequences (ha : Continuous a)
    (he : ∀ β (B : ℕ → Budget), Approaches q β B → ∀ ι : (n : ℕ) → Initial d (B n),
      Tendsto (fun n => L (B n) (ι n)/(B n).t) atTop (𝓝 (a β))) :
    FirstOrder q L a := by
  intro R _ ε hε
  by_contra! hn
  choose B hB hw ι hi using hn
  have ht : Tendsto (fun i => (B i).N) atTop atTop := tendsto_atTop_mono hB tendsto_id
  obtain ⟨β,_,φ,hφ,hβ⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
    (x := fun n => (B n).beta q) (fun i => abs_le.mp (hw i))
  have hl := he β (B ∘ φ) ⟨ht.comp hφ.tendsto_atTop,hβ⟩ (fun n => ι (φ n))
  have hv := (hl.sub ((ha.tendsto β).comp hβ)).abs
  rw [sub_self,abs_zero] at hv
  obtain ⟨j,hj⟩ := (hv.eventually (gt_mem_nhds hε)).exists
  have hk := hi (φ j)
  rw [Budget.scaled_error] at hk
  exact hk.not_ge (mul_le_mul_of_nonneg_right (le_of_lt hj) (B (φ j)).t_pos.le)

namespace Cut

theorem Singular.exact_window {C : Cut d} {D : Arm d} (h : C.Singular D)
    (hS : D.Standard) (hu : D.Uniform C.q C.p) (R : ℝ) :
    ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ ν ∈ C.prices D, C.ExactValue D ν b := by
  obtain ⟨r,hr,he⟩ := h.exact_value hS (h.both hS hu)
  obtain ⟨n,hn⟩ := window_local C.q R hr
  exact ⟨n,fun b hb hw ν hv => he ν hv b (hn b hb hw)⟩

end Cut
end Whittle
