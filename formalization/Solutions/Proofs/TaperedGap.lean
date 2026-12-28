/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianComparison

/-! # Moving the center of Gaussian midpoint differences -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {g : V d → ℝ} {K : ℝ}

theorem midGap_twice (g : V d → ℝ) (v x : V d) :
    midGap g ((2:ℝ) • v) x =
      midGap g v (x+v) + 2*midGap g v x + midGap g v (x-v) := by
  simp only [midGap,two_smul,← add_assoc,← sub_sub,sub_add_cancel,add_sub_cancel_right]
  ring

namespace Cut

def tapered (C : Cut d) (D : Arm d) (g : V d → ℝ) (v q : V d) :=
  ∫ z, taper z * midGap g v (q+C.sample D z) ∂stdGaussian (V d)

variable {C : Cut d} {D : Arm d} {ν β J : ℝ} {L : V d →L[ℝ] V d} {m v q : V d}

theorem sample_int (hl : ValueLip g K) (C : Cut d) (D : Arm d) (v q : V d) :
    Integrable (fun z => midGap g v (q+C.sample D z)) (stdGaussian (V d)) ∧
    (∫ z, midGap g v (q+C.sample D z) ∂stdGaussian (V d)) = midGap (C.smooth D g) v q := by
  obtain ⟨hi,he⟩ := midGap_integral hl C D v q
  rw [← C.sample_law D] at hi he
  rw [integral_map (C.sample D).continuous.aemeasurable hi.aestronglyMeasurable] at he
  exact ⟨hi.comp_measurable (C.sample D).continuous.measurable,he⟩

theorem tapered_twice (hl : ValueLip g K) (C : Cut d) (D : Arm d) (v q : V d) :
    C.tapered D g ((2:ℝ) • v) q =
      C.tapered D g v (q+v) + 2*C.tapered D g v q + C.tapered D g v (q-v) := by
  have hi (w : V d) := taper_int (sample_int hl C D v w).1
  unfold tapered
  rw [← integral_const_mul,← integral_add (hi (q+v)) ((hi q).const_mul 2),
      ← integral_add (f := fun z => taper z * midGap g v (q+v+C.sample D z) +
        2*(taper z * midGap g v (q+C.sample D z))) ((hi (q+v)).add ((hi q).const_mul 2)) (hi (q-v))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [midGap_twice,show q+C.sample D z+v = q+v+C.sample D z by abel,
      show q+C.sample D z-v = q-v+C.sample D z by abel]
  ring

def shiftRate (L : V d →L[ℝ] V d) := 1+2*‖L‖^2

theorem shiftRate_pos (L : V d →L[ℝ] V d) : 0 < shiftRate L := by unfold shiftRate; positivity

theorem shiftRate_bound (L : V d →L[ℝ] V d) (m : V d) (hq : ‖q‖ ≤ 1) :
    ‖L (m-q)‖^2 ≤ shiftRate L * (1+‖m‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hq)) (norm_nonneg L))) 2).trans ?_
  rw [mul_pow,shiftRate]
  nlinarith only [mul_nonneg (sq_nonneg ‖L‖) (sq_nonneg (‖m‖-1)),sq_nonneg ‖m‖]

namespace Candidate
variable (H : C.Candidate D ν β K J g) (h : C.Singular D) (hS : D.Standard)
include H h hS

theorem tapered_strict (hs : C.Strict D ν) (hr : C.Rank D)
    (hv : v ∈ tangent d) (hp : C.proj D v ≠ 0) : 0 < C.tapered D g v 0 :=
  (taper_pos_iff (sample_int H.normal.lip C D v 0).1
    (fun z => midGap_nonneg H.normal.convex hv
      (by rw [zero_add]; exact sample_tangent h hS.1 z))).mpr
    ((H.gap_pos h hS hs hr hv hp (tangent d).zero_mem).trans_eq
      (sample_int H.normal.lip C D v 0).2.symm)

theorem tapered_compare (hL : C.Lifts D L) (hm : m ∈ tangent d)
    (hv : v ∈ tangent d) (hq : q ∈ tangent d) (hb : ‖q‖ ≤ 1) :
    exp (-shiftRate L * (1+‖C.proj D m‖^2)) * C.tapered D g v q ≤ midGap (C.smooth D g) v m := by
  let u := L (C.proj D m-q)
  have hn (z) := midGap_nonneg H.normal.convex hv ((tangent d).add_mem hq (sample_tangent h hS.1 z))
  have ht := taper_compare
    ((midGap_cont H.normal.lip.cont v).comp (continuous_const.add (C.sample D).continuous))
    hn (fun z => H.normal.lip.mid_bound v _) u
  have hg : 0 ≤ C.tapered D g v q :=
    integral_nonneg fun z => mul_nonneg (taper_pos z).le (hn z)
  have hu : -shiftRate L * (1+‖C.proj D m‖^2) ≤ -‖u‖^2 := by
    rw [neg_mul]
    exact neg_le_neg (shiftRate_bound L _ hb)
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hg).trans (ht.trans_eq ?_)
  rw [← (sample_int H.normal.lip C D v m).2]
  apply integral_congr_ae
  refine ae_of_all _ fun z => (H.normal.factor.midGap hv).eq
    ((tangent d).add_mem hq (sample_tangent h hS.1 (u+z)))
    ((tangent d).add_mem hm (sample_tangent h hS.1 z)) ?_
  simp only [Pi.add_apply,map_add]
  rw [show C.proj D (C.sample D u) = _ from hL (C.proj D m-q),map_sub,proj_proj]
  abel

end Candidate
end Cut
end Whittle
