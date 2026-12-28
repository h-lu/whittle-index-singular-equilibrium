/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalOrder
public import Solutions.Proofs.QuadraticLoss
public import Solutions.Proofs.RayPrice

/-! # Uniform comparison of the two finite-population values -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ}

theorem gain_error (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget) (ι : Initial d b) :
    |D.gain b ι - b.t*C.gainCoefficient D ν (b.beta C.q)| ≤
    |D.lossW b ι - b.t*C.leadW D ν (b.beta C.q)| +
    |D.lossOpt b ι - b.t*C.leadOpt D ν (b.beta C.q)| := by
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  congr 1
  unfold Arm.gain Arm.lossW Arm.lossOpt gainCoefficient leadW leadOpt
  ring

theorem Singular.gain_first (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hs : C.Strict D ν) :
    FirstOrder C.q D.gain (C.gainCoefficient D ν) := by
  intro R hR ε he
  obtain ⟨n,hn⟩ := h.first_order hS hu hs.mem R hR _ (half_pos he)
  obtain ⟨m,hm⟩ := h.opt_first hS hs R hR _ (half_pos he)
  refine ⟨max n m,?_⟩
  intro b hb hw ι
  obtain ⟨ha,hb⟩ := max_le_iff.mp hb
  refine (C.gain_error D ν b ι).trans ((add_le_add (hn b ha hw ι) (hm b hb hw ι)).trans ?_)
  exact le_of_eq (by rw [← add_mul,add_halves])

theorem Singular.gain_quadratic (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hs : C.Strict D ν) (hr : C.Rank D) :
    Quadratic C.q D.gain (C.gainCoefficient D ν) := by
  intro R hR
  obtain ⟨M,hM,n,hn⟩ := h.quadratic hS hu hs.mem hr R hR
  obtain ⟨L,hL,m,hm⟩ := h.opt_quadratic hS hs hr R hR
  refine ⟨M+L,add_pos hM hL,max n m,?_⟩
  intro b hb hw ι
  obtain ⟨ha,hb⟩ := max_le_iff.mp hb
  rw [add_mul]
  exact (C.gain_error D ν b ι).trans (add_le_add (hn b ha hw ι) (hm b hb hw ι))

theorem Singular.gain_cont (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hs : C.Strict D ν) :
    Continuous (C.gainCoefficient D ν) := by
  obtain ⟨T⟩ := h.trackingData hS ν
  exact (h.continuous_JW hS hu ν).sub (T.opt_lip h hS hs).continuous

end Cut
end Whittle
