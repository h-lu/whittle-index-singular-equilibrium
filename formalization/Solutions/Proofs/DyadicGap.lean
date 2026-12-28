/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Directional
public import Solutions.Proofs.TaperedGap

/-! # Dyadic midpoint comparison and the Hessian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
open scoped ContDiff
variable {d : ℕ} {f g : V d → ℝ} {x v q : V d}

theorem diagonal_lower (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (hc : ∀ n : ℕ, ((1/2:ℝ)^n)^2 * c ≤ midGap f (((1/2:ℝ)^n) • v) x) :
    c ≤ diagonal 2 f x v := by
  by_contra! h
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    ((diagonal_cont hf v).continuousAt.eventually (gt_mem_nhds h))
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n * ‖v‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).mul_const ‖v‖
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  let w := (1/2:ℝ)^n • v
  have hw : ‖w‖ < r := by
    rw [show w = (1/2:ℝ)^n • v from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact hn
  have hu (t : ℝ) (hu : t ∈ Set.Ioo (0:ℝ) 1) (z : V d) (hz : ‖z‖ < r) :
      diagonal 2 f (x+t • z) v < c := by
    apply hb
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2.le).trans_lt hz
  obtain ⟨a,ha,he⟩ := expand_two hf x w
  obtain ⟨b,hb',he'⟩ := expand_two hf x (-w)
  have ha' := mul_lt_mul_of_pos_left (hu a ha w hw) (show 0 < ((1/2:ℝ)^n)^2 by positivity)
  have hb'' := mul_lt_mul_of_pos_left (hu b hb' (-w) (by rwa [norm_neg]))
    (show 0 < ((1/2:ℝ)^n)^2 by positivity)
  have hh := hc n
  change _ ≤ midGap f w x at hh
  rw [midGap,sub_eq_add_neg x w,he,he',map_neg,
      show -w = (-((1/2:ℝ)^n)) • v by rw [neg_smul],
      show w = (1/2:ℝ)^n • v from rfl,diagonal_smul,diagonal_smul,neg_sq] at hh
  unfold w at ha' hb''
  rw [← neg_smul] at hb''
  linarith only [hh,ha',hb'']

namespace Cut
variable {C : Cut d} {D : Arm d} {ν β K J : ℝ} {L : V d →L[ℝ] V d}

theorem Candidate.dyadic (H : C.Candidate D ν β K J g) (h : C.Singular D)
    (hS : D.Standard) (hL : C.Lifts D L) (hx : x ∈ tangent d) (n : ℕ)
    (hv : v ∈ tangent d) (hq : q ∈ tangent d) (hb : ‖q‖ + ‖v‖ ≤ 1) :
    ((1/2:ℝ)^n)^2 * (exp (-shiftRate L * (1+‖C.proj D x‖^2)) * C.tapered D g v q) ≤
      midGap (C.smooth D g) (((1/2:ℝ)^n) • v) x := by
  induction n generalizing v q with
  | zero =>
    rw [pow_zero,one_pow,one_mul,one_smul]
    exact H.tapered_compare h hS hL hx hv hq ((le_add_of_nonneg_right (norm_nonneg _)).trans hb)
  | succ n ih =>
    let w := (1/2:ℝ) • v
    have hw : w ∈ tangent d := (tangent d).smul_mem _ hv
    have he : ‖w‖ = ‖v‖/2 := by unfold w; rw [norm_smul]; norm_num; ring
    have h₁ := ih hw ((tangent d).add_mem hq hw) (by linarith only [he,hb,norm_add_le q w])
    have h₂ := ih hw hq (by linarith only [he,hb,norm_nonneg v])
    have h₃ := ih hw ((tangent d).sub_mem hq hw) (by linarith only [he,hb,norm_sub_le q w])
    have hg := tapered_twice H.normal.lip C D w q
    rw [show (2:ℝ) • w = v by unfold w; module] at hg
    rw [hg,pow_succ (1/2:ℝ) n,mul_smul]
    change _ ≤ midGap (C.smooth D g) (((1/2:ℝ)^n) • w) x
    linarith only [h₁,h₂,h₃]

end Cut
end Whittle
