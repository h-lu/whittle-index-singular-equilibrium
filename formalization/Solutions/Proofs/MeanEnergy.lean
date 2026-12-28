/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ChordGap

/-! # Bellman residual controls the squared displacement of the visible mean -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open scoped ContDiff
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K r c R : ℝ} {x u w : V d}

theorem actionMean_sub (C : Cut d) (D : Arm d) (x u w : V d) :
    C.actionMean D x u - C.actionMean D x w = C.proj D (C.B D (u-w)) := by
  rw [actionMean,actionMean,← map_sub,drift,drift,add_sub_add_left_eq_sub,map_sub (C.B D)]

theorem Candidate.mean_energy (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hD : D.Stochastic)
    (hf : ContDiff ℝ ∞ (C.projectedSmooth D (C.v D ν β)))
    (hd : ∀ m ∈ C.visible D, ‖m‖ ≤ r → ∀ v ∈ C.visible D,
        c * ‖v‖^2 ≤ diagonal 2 (C.projectedSmooth D (C.v D ν β)) m v)
    (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) (hw : w ∈ C.minimizers D ν β x)
    (ha : ‖C.actionMean D x u‖ ≤ r) (hb : ‖C.actionMean D x w‖ ≤ r) :
    c * ‖C.actionMean D x u - C.actionMean D x w‖^2 ≤ 4 * C.residual D ν β x u := by
  have ht := chord_midpoint hf hd (C.actionMean_mem D x u) (C.actionMean_mem D x w) ha hb
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have he : (1/2:ℝ)+1/2 = 1 := by norm_num
  have hz := H.residual_nonneg hx (C.actions_convex β x hu hw.1 hp hp he)
  have hw' : C.residual D ν β x w = 0 := hw.2
  have hq : C.actionMean D x ((1/2:ℝ) • u + (1/2:ℝ) • w) =
      (1/2:ℝ) • C.actionMean D x u + (1/2:ℝ) • C.actionMean D x w := by
    simp only [actionMean,drift_combination _ _ _ _ _ he,map_add,map_smul]
  simp only [residual,objective,H.smooth_mean h hD hx,dot_add,dot_smul,hq] at hz hw' ⊢
  linarith only [ht,hz,hw']

theorem Singular.mean_energy (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) (hR : 0 < R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ β, |β| ≤ R → ∀ x ∈ tangent d, ∀ u ∈ C.actions β x,
      ∀ w ∈ C.minimizers D ν β x, ∀ r, ‖x‖ ≤ r → ‖u‖ ≤ r → ‖w‖ ≤ r →
        ‖C.actionMean D x u - C.actionMean D x w‖^2 ≤ A*exp (B*r^2) * C.residual D ν β x u := by
  obtain ⟨a,ha,hA⟩ := linear_bound (C.A D)
  obtain ⟨b,hb,hB⟩ := linear_bound (C.B D)
  obtain ⟨c,M,hc,hM,hd⟩ := Proofs.curvature _ _ _ _ hS h hs hr R hR
  obtain ⟨L,hL⟩ := hr.lift h hS.1
  obtain ⟨T⟩ := h.trackingData hS ν
  let k := 1+a+b
  have hk : 0 < k := by unfold k; positivity
  refine ⟨4/c,M*k^2,by positivity,by positivity,?_⟩
  intro β hβ x hx u hu w hw r hrx hru hrw
  have H := T.optimal h hS hs β
  have hn (v : V d) (hv : ‖v‖ ≤ r) : ‖C.actionMean D x v‖ ≤ k*r := by
    apply (C.norm_proj _ _).trans
    rw [drift]
    refine (norm_add_le _ _).trans ?_
    have he := (hA x).trans (mul_le_mul_of_nonneg_left hrx ha)
    have he' := (hB v).trans (mul_le_mul_of_nonneg_left hv hb)
    unfold k
    linarith only [he,he',hrx,norm_nonneg x]
  have ht (m : V d) (hm : m ∈ C.visible D) (hrm : ‖m‖ ≤ k*r) (v : V d) (hv : v ∈ C.visible D) :
      c * exp (-(M*k^2*r^2)) * ‖v‖^2 ≤ diagonal 2 (C.projectedSmooth D (C.v D ν β)) m v := by
    rw [diagonal_two]
    refine le_trans ?_ ((hd β hβ).2 _ (visible_mem hm) _ hv)
    rw [proj_self hm]
    gcongr
    rw [neg_mul,mul_assoc,← mul_pow]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrm 2) hM.le)
  have hs' := H.mean_energy h hS.1 (H.smooth_input.smooth hL) ht hx hu hw (hn u hru) (hn w hrw)
  rw [Real.exp_neg] at hs'
  field_simp at hs' ⊢
  linarith only [hs']

end Cut
end Whittle
