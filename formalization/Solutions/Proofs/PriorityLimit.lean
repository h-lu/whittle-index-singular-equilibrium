/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LipschitzLimit
public import Solutions.Proofs.Quota

/-! # Stationary convergence in the entire fluctuation window without rank -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {β q : ℝ} {B : ℕ → Budget}
    {π : ℕ → CountLaw d} {μ : Measure (V d)}

theorem Approaches.sub (hb : Approaches q β B) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Approaches q β (B ∘ φ) := ⟨hb.1.comp hφ,hb.2.comp hφ⟩

theorem Approaches.window (hb : Approaches q β B) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, Whittle.window q R (B n) := by
  obtain ⟨R,hR,_,hr⟩ := bound_sequence hb.2
  exact ⟨R,hR,hr⟩

theorem Cut.Singular.priority_invariant (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hb : Approaches C.q β B)
    (hi : ∀ n, D.StationaryW (B n) (π n))
    (hw : WeakL (fun n => C.scaledLaw (B n) (π n)) μ) : C.WInvariant D β μ := by
  refine ⟨hw.1,hw.carried (fun i => h.scaled_carried (hi i)),?_⟩
  obtain ⟨R,hR,hr⟩ := hb.window
  obtain ⟨M,hM⟩ := h.plain_rate hS
  symm
  apply hw.link (hw.evolve C D hb.2)
  intro g K hg hk
  obtain ⟨L,_,hl⟩ := hM.mean h hS hu hR hg.nonneg
  have ht := ((Budget.t_tendsto hb.1).sqrt).const_mul L
  rw [Real.sqrt_zero,mul_zero] at ht
  apply small_difference ht
  refine Eventually.of_forall fun i => ?_
  have he := C.Q_continuous D ((B i).beta C.q) hg.cont hk
  have hj : Integrable g (evolveW C D ((B i).beta C.q) (C.scaledLaw (B i) (π i))) :=
    bounded_int hg.cont hk
  rw [(Cut.evolve_integral hj).2,((hi i).scaled_int _ hg.cont.measurable).2,
    ((hi i).scaled_int _ he.measurable).2]
  exact hl _ (hr i) _ (hi i) g hg

theorem Cut.Singular.priority_limit (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hb : Approaches C.q β B)
    (hi : ∀ n, D.StationaryW (B n) (π n)) :
    LawLimit (fun n => C.scaledLaw (B n) (π n)) (C.mu D β) := by
  obtain ⟨R,hR,hr⟩ := hb.window
  obtain ⟨c,M,hc,hM,ht⟩ := h.window_tail hS hu hR
  have hI := h.stationary hS hu β
  refine weak_identify (fun _ => inferInstance) hI.1 hc hM.le
    (fun i => (ht _ (hr i) _ (hi i)).1) ?_
  intro φ hφ ν hw
  exact h.invariant_unique hS hu (h.priority_invariant hS hu (hb.sub hφ)
    (π := π ∘ φ) (fun i => hi _) hw) hI

end Whittle
