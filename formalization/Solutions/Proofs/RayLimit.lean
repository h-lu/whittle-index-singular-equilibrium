/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RayStep

/-! # Deterministic comparison from the scaled finite-horizon Bellman inequalities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K a : ℝ} {x u : V d}

theorem le_of_rays {x y M : ℝ} (h : ∀ a : ℝ, 0 ≤ a → a*x ≤ a*y+M) : x ≤ y := by
  by_contra! hn
  have hp := sub_pos.mpr hn
  have he := h ((|M|+1)/(x-y)) (by positivity)
  have hh := div_mul_cancel₀ (|M|+1) hp.ne'
  rw [mul_sub] at hh
  linarith only [he,hh,le_abs_self M]

theorem ray_partial (C : Cut d) (hD : D.Stochastic) (ν : ℝ)
    {M : ℝ} {g : V d → ℝ} (ha : 0 ≤ a) (hg : ∀ y, |g y| ≤ K*‖y‖)
    (he : ∀ x ∈ tangent d,
      |g (a • x) - a*C.wCost D ν 0 x - g (a • C.f D 0 x)| ≤ M)
    (hx : x ∈ tangent d) (n : ℕ) :
    |g (a • x) - a * ∑ i ∈ range n, C.deterministicCosts D ν x i| ≤
      n*M + K*(a * ‖(C.f D 0)^[n] x‖) := by
  have ht (j : ℕ) :
      |g (a • x) - a * ∑ i ∈ range j, C.deterministicCosts D ν x i -
      g (a • (C.f D 0)^[j] x)| ≤ j*M := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := he _ (C.f_pow_mem hD 0 hx j)
      rw [sum_range_succ,Function.iterate_succ_apply',deterministicCosts,Nat.cast_succ,
        add_mul,one_mul,abs_le]
      rw [abs_le] at ih hh
      constructor <;> linarith only [ih,hh]
  have hl := hg (a • (C.f D 0)^[n] x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at hl
  have hp := ht n
  rw [abs_le] at hp hl ⊢
  constructor <;> linarith only [hp,hl]

theorem Candidate.ray_comparison (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (he : ∀ x ∈ tangent d, C.w β x ∈ C.minimizers D ν β x)
    (hx : x ∈ tangent d) (hw : u ∈ C.actions 0 x) :
    C.DW D ν x ≤ dot (C.cost D ν) u + C.DW D ν (C.drift D x u) := by
  obtain ⟨M,hm⟩ := H.ray_steps h he
  let y := C.drift D x u
  have hy : y ∈ tangent d := C.drift_mem hS.1 hx u
  have ht (n : ℕ) : (∑ i ∈ range n, C.deterministicCosts D ν x i) ≤
      dot (C.cost D ν) u + (∑ i ∈ range n, C.deterministicCosts D ν y i) +
      K * (‖(C.f D 0)^[n] x‖ + ‖(C.f D 0)^[n] y‖) := by
    apply le_of_rays (M := n*M+n*M+M)
    intro a ha
    have hl {v : V d} (hv : v ∈ tangent d) :=
      C.ray_partial hS.1 ν ha H.normal.absolute (fun v hv => (hm a ha v hv).1) hv n
    have h1 := (abs_le.mp (hl hx)).1
    have h2 := (abs_le.mp (hl hy)).2
    have h3 := (hm a ha x hx).2 u hw
    change C.v D ν β _ ≤ _ + C.v D ν β (a • y) + _ at h3
    linarith only [h1,h2,h3]
  have hf := ((h.deterministic_sum hS hu hx).tendsto_atTop_zero.add
    (h.deterministic_sum hS hu hy).tendsto_atTop_zero).const_mul K
  have hr := (((h.ray_sum hS hu ν hy).hasSum.tendsto_sum_nat).const_add
    (dot (C.cost D ν) u)).add hf
  rw [add_zero,mul_zero,add_zero] at hr
  exact le_of_tendsto_of_tendsto ((h.ray_sum hS hu ν hx).hasSum.tendsto_sum_nat)
    hr (Eventually.of_forall ht)

theorem Singular.improves (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hs : C.Strict D ν) (hr : C.Rank D)
    (hi : ∃ x u, C.Improving D ν x u) :
    (∀ β, C.JOpt D ν β < C.JW D ν β) ∧ OnWindows C.q Budget.t D.gain := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨x,u,hx,hw,hi⟩ := hi
  have hp (β : ℝ) : C.JOpt D ν β < C.JW D ν β := by
    have H := T.optimal h hS hs β
    apply lt_of_le_of_ne (H.gain_nonneg h hS hu)
    intro he
    exact hi.not_ge (H.ray_comparison h hS hu ((H.gain_eq h hS hu hr).mp he.symm) hx hw)
  exact ⟨hp,(h.gain_first hS hu hs).onWindows (h.gain_cont hS hu hs) (fun β => sub_pos.mpr (hp β))⟩

end Cut
end Whittle
