/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogCorrection

/-! # The third-order error bound over all of frequency space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Whittle.Fourier
open Real (exp exp_pos)
namespace Support.Lattice.Roots
variable {d k : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {R : Roots d k}

def truncatedCF (R : Roots d k) (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) :=
  (box b.t).indicator (R.retainedCF C D b m l)

def approxCF (R : Roots d k) (C : Cut d) (D : Arm d) (t : ℝ) (w : V d) (s : V k) :=
  R.normalCF C D s * (1+t*firstLog C D w (R.freq s) +
    (t:ℂ)^2*secondFactor C D w (R.freq s))

theorem inside {s : V k} {t W : ℝ} (ht : 0 < t) (hs : 2*‖s‖ ≤ W) (he : t*W ≤ 1/4) :
    s ∈ box t := by
  rw [mem_box]
  intro i
  apply (abs_coord _ _).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs ht.le,he]

theorem comparison (R : Roots d k) (hS : D.Standard) (h : C.Singular D)
    (hf : Feasible b m l) (s : V k) {A : ℝ}
    (hy : ‖R.normalCF C D s‖ ≤ A)
    (hx : s ∈ box b.t → ‖R.retainedCF C D b m l s‖ ≤ A) :
    let x := C.X b m
    let u := C.U b m l
    ‖R.truncatedCF C D b m l s - R.approxCF C D b.t (x-u) s‖ ≤
      A*(200*(b.t*(R.majorConst*size x u*(1+‖s‖)^5))^3) := by
  let x := C.X b m
  let u := C.U b m l
  let v := R.freq s
  let W := R.majorConst*size x u*(1+‖s‖)^5
  have ht := b.t_pos
  obtain ⟨hq,hv,_⟩ := R.freq_bound s
  obtain ⟨he,hW,hv',hs⟩ := R.major x u s
  obtain ⟨ha,hb,hc⟩ := frequency_terms h hS.1 hq hv x u
  rw [← he] at ha hb hc
  have h₁ : ‖R.truncatedCF C D b m l s‖ ≤ A := by
    by_cases hh : s ∈ box b.t
    · rw [truncatedCF,Set.indicator_of_mem hh]
      exact hx hh
    rw [truncatedCF,Set.indicator_of_notMem hh,norm_zero]
    exact (norm_nonneg _).trans hy
  have hm : R.approxCF C D b.t (x-u) s = R.normalCF C D s *
      multiplier (b.t*firstLog C D (x-u) v) ((b.t:ℂ)^2*secondLog C D (x-u) v) := by
    unfold approxCF multiplier secondFactor v
    ring
  dsimp only
  rw [hm]
  have hn : 0 < W := zero_lt_one.trans_le hW
  refine perturbed_product (r := logSum C D b m l v - normalLog C D v) (by positivity)
    ?_ ?_ h₁ hy ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left ha ht.le
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_pow]
    exact mul_le_mul_of_nonneg_left (hb.trans (le_self_pow₀ hW (by decide : 2 ≠ 0))) (sq_nonneg _)
  intro hu
  obtain ⟨hl,hd⟩ := log_correction C hS.1 hf hv' hW hu hc
  refine ⟨?_,hd⟩
  rw [truncatedCF,Set.indicator_of_mem (inside ht hs hu),retainedCF,freq_char,
    R.normal_eq hS.1 h]
  change charFun (partLaw C D b m l false) v =
    Complex.exp (normalLog C D v) * Complex.exp (logSum C D b m l v - normalLog C D v)
  rw [← Complex.exp_add,add_sub_cancel,hl]

theorem Valid.approx (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ b m l, Feasible b m l →
    let s := size (C.X b m) (C.U b m l)
    b.t*s ≤ ε → ∀ z,
      ‖R.truncatedCF C D b m l z - R.approxCF C D b.t (C.X b m-C.U b m l) z‖ ≤
      (200*R.majorConst^3*b.t^3*s^3)*((1+‖z‖)^15*exp (-c*‖z‖^2)) := by
  obtain ⟨c,ε,hc,he,hg,ha⟩ := hR.decay hS h
  refine ⟨c,ε,hc,he,fun b m l hf ht z =>
    (R.comparison hS h hf z (hg z) (ha b m l hf ht z)).trans_eq ?_⟩
  ring

end Support.Lattice.Roots
end Whittle
