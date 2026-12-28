/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridConvex

/-! # Summation by parts for convex midpoint errors under a decaying weight -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice.Grid
variable {k : ℕ} {a : V k} {t W K : ℝ} {p : V k → ℝ}

theorem axis_bound (hw : SumAt a t wt W) (ht : 0 < t) (hu : t ≤ 1)
    (hp : ValueLip p K) (i : State k) :
    ∃ g, SumAt a t g 0 ∧ ∀ z, wt z * midGap p (step t i) z ≤ g z +
      (slope k * K * (k:ℝ)^2 * t^2) * wt z := by
  let v := step t i
  let D := fun z => wt z * (p (z+v) - p z)
  have hb (z) : |D z| ≤ (K*‖v‖)*wt z := by
    rw [show D z = _ from rfl,abs_mul,abs_of_pos (wt_pos _),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (wt_pos z).le
    simpa only [add_sub_cancel_left] using hp.bound (z+v) z
  obtain ⟨F,hF,_⟩ := (hw.mul (K*‖v‖)).dominated ht hb
  have hm : SumAt a t (fun z => D (z-v)) F := by
    unfold v
    rw [step_int]
    exact hF.move _
  refine ⟨_,by simpa only [sub_self] using hF.sub hm,fun z => ?_⟩
  have hn : ‖z-(z-v)‖ = k*t := by rw [sub_sub_cancel,step_norm ht]
  have hl := wt_move (x := z) (y := z-v)
    (hn.trans_le (mul_le_of_le_one_right (by positivity) hu))
  have hx := hp.bound z (z-v)
  rw [hn] at hl hx
  have hh := (le_abs_self ((wt (z-v)-wt z)*(p z-p (z-v)))).trans
    ((abs_mul _ _).trans_le (mul_le_mul hl hx (abs_nonneg _) ((abs_nonneg _).trans hl)))
  change wt z * midGap p v z ≤ D z - D (z-v) + _
  simp only [midGap,D,sub_add_cancel]
  linarith only [hh]

def factor (k : ℕ) (K : ℝ) := 1+(k:ℝ)*(slope k*K*k^2)

theorem factor_pos (k : ℕ) (hK : 0 ≤ K) : 0 < factor k K := by
  have := slope_pos k
  unfold factor
  positivity

theorem parts (hw : SumAt a t wt W) (ht : 0 < t) (hu : t ≤ 1) (hp : ValueLip p K) :
    ∃ g, SumAt a t g (factor k K * t^2 * W) ∧ ∀ z, wt z * (t^2 + coordGap p t z) ≤ g z := by
  choose g hg hh using axis_bound hw ht hu hp
  have hd := (SumAt.sum hg).add (hw.mul (factor k K * t^2))
  rw [sum_const_zero,zero_add] at hd
  refine ⟨_,hd,fun z => ?_⟩
  have hb := sum_le_sum (s := univ) fun i _ => hh i z
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hb
  dsimp only [factor,coordGap]
  linarith only [hb]

theorem convex_error {f : V k → ℝ} {F B : ℝ} (hf : SumAt a t f F) (hi : Integrable f)
    (hk : 0 < k) (ht : 0 < t) (hu : t ≤ 1) (hp : ValueLip p K) (hc : ConvexOn ℝ Set.univ p)
    (hB : 0 ≤ B) (hb : ∀ z, ∀ w ∈ cell 0 t,
      |midGap f w z| ≤ B * (wt z * (t^2 + midGap p w z))) :
    |F - ∫ z, f z| ≤ B * (factor k K * t^2 * integralBound k) := by
  obtain ⟨W,hw,hW⟩ := wt_sum a ht hu
  obtain ⟨g,hg,he⟩ := parts hw ht hu hp
  refine (sum_error hf hi ht (hg.mul B) fun z w hv => (hb z w hv).trans
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (gap_le hc hk ht hv z)) (wt_pos z).le).trans (he z)) hB)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW
    (mul_nonneg (factor_pos _ hp.pos).le (sq_nonneg _))) hB

end Support.Lattice.Grid
end Whittle
