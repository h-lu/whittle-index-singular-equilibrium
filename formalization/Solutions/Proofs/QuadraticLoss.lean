/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LeadingLoss
public import Solutions.Proofs.Poisson

/-! # The rank-dependent second-order bound by a stationary Poisson test -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ}

set_option maxHeartbeats 800000 in
theorem Singular.poisson_test (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hr : C.Rank D) (hv : ν ∈ C.prices D) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ R →
      WeightedTest (fun x => C.hW D ν β (C.proj D x)) K := by
  obtain ⟨hc,_,ht⟩ := Proofs.poisson d D C hS h hu hr ν hv
  obtain ⟨K,_,hK,_,_,hk⟩ := ht R hR
  refine ⟨K,hK,?_⟩
  intro β hb
  refine ⟨hK.le,?_,?_,?_⟩
  · simpa only [Function.comp_def] using hc.comp (show Continuous (fun x : V d => (β,x)) by fun_prop)
  · intro x
    exact (hk β hb _ (C.proj_tangent D x)).2.1.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (C.norm_proj D x) _) hK.le)
  · intro x y
    have he := (hk β hb _ (C.proj_tangent D x)).2.2 _ (C.proj_tangent D y)
    rw [← map_sub] at he
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add_right (C.norm_proj D x) _) (C.norm_proj D y)) hK.le)
      (C.norm_proj D _) (by positivity) (by positivity))

theorem Singular.cost_rate (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hr : C.Rank D) (hv : ν ∈ C.prices D) (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b, window C.q R b → ∀ π, D.StationaryW b π →
      |C.finiteCost D ν b π - C.JW D ν (b.beta C.q)| ≤ L*b.t := by
  obtain ⟨K,hK,hk⟩ := h.poisson_test hS hu hr hv hR
  obtain ⟨_,HM⟩ := h.projected_rate hS hr
  obtain ⟨L,hL,hl⟩ := HM.mean h hS hu hR hK.le
  obtain ⟨_,he,_⟩ := Proofs.poisson d D C hS h hu hr ν hv
  refine ⟨L,hL,?_⟩
  intro b hw π H
  have hl' := hl b hw π H _ (hk _ hw)
  simp only [C.proj_proj D] at hl'
  let β := b.beta C.q
  have hj : C.JW D ν β = ∫ _ : Counts d, C.JW D ν β ∂π.toMeasure := by
    rw [integral_const,probReal_univ,one_smul]
  apply le_trans _ hl'
  apply le_of_eq
  congr 1
  rw [finiteCost,(H.scaled_int _ (C.wCost_fixed D ν _).measurable).2,hj,
    ← integral_sub (H.onSet.integrable _) (H.onSet.integrable _),
    ← integral_sub (H.onSet.integrable _) (H.onSet.integrable _)]
  apply integral_congr_ae
  filter_upwards [H.onSet.ae] with m hm
  have hx := h.X_mem (mem_countSet.mp hm)
  have he' := (he β _ hx).2.2.2
  rw [(he β _ hx).2.1,(h.hW_proj hS.1 ν β).projected_integral h hS.1 β hx] at he'
  exact he'.symm

theorem Singular.quadratic (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hv : ν ∈ C.prices D)
    (hr : C.Rank D) : Quadratic C.q D.lossW (C.leadW D ν) := by
  intro R hR
  obtain ⟨M,hM,n,hm⟩ := h.loss_compare hS hu hv hR
  obtain ⟨L,hL,hl⟩ := h.cost_rate hS hu hr hv hR
  refine ⟨M+L+1,by positivity,n,?_⟩
  intro b hb hw ι
  obtain ⟨π,H,hπ⟩ := Arm.w_transfer hS.1 ι
  have hd := abs_le.mp (hm b hb hw π H ι hπ)
  have hc := abs_le.mp (hl b hw π H)
  have ht := b.t_pos
  rw [b.scaled_error,leadW,sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht.le
  rw [abs_le]
  constructor <;> linarith

end Cut
end Whittle
