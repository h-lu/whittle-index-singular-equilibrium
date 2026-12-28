/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EndpointDirection

/-! # An expanding scalar on every zero-cost endpoint transition -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {w : V d} {β a : ℝ}

/-- Subtracting a small stable norm converts the signed action drift to
state drift. A ray of the covariance range still points strictly upward. -/
theorem Direction.expand (H : C.Direction D β w a) (hS : D.Standard) :
    ∃ f : V d → ℝ, ∃ K r : ℝ, 0 < r ∧ ValueLip f K ∧ f 0 = 0 ∧
      (∀ R : ℝ, ∃ z ∈ LinearMap.range (linear (C.cov D)), R < f z) ∧
      ∀ x ∈ tangent d, ∀ u ∈ C.actions β x, dot (C.cost D (C.endpoint D β)) u = 0 →
        f x + r*‖x‖ - |β| ≤ f (C.drift D x u) := by
  obtain ⟨B,hB⟩ := C.stable hS
  have hb := zero_lt_one.trans_le hB.one
  obtain ⟨z,hz,hp⟩ := H.visible
  have hz' : z ∈ tangent d := by
    obtain ⟨q,rfl⟩ := hz
    exact C.cov_mem hS.1 q
  have ha := H.pos
  let r := min a (dot w z / (‖z‖+1)) / B
  have hr : 0 < r := by unfold r; positivity
  have he : r * B = min a (dot w z / (‖z‖+1)) := div_mul_cancel₀ _ hb.ne'
  have hr₁ : r*B ≤ a := he.trans_le (min_le_left _ _)
  have hr₂ : r*B*(‖z‖+1) ≤ dot w z :=
    (le_div_iff₀ (by positivity)).mp (he.trans_le (min_le_right _ _))
  let f := fun x => dot w x - r * tangentExt (stableNorm C D) x
  have hv (x : V d) (hx : x ∈ tangent d) :
      f x = dot w x - r*stableNorm C D x := by unfold f; rw [tangentExt_eq hx]
  have hf := ValueLip.extend hb.le hB.lip
  refine ⟨f,‖w‖+r*B,r,hr,⟨by positivity,?_⟩,?_,?_,?_⟩
  · intro x y
    unfold f
    rw [sub_sub_sub_comm,← dot_sub,← mul_sub,add_mul,mul_assoc r]
    refine (abs_sub _ _).trans (add_le_add (abs_dot _ _) ?_)
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hf.bound _ _) hr.le
  · rw [hv _ (tangent d).zero_mem,stable_zero]
    simp [dot]
  · intro R
    have h₀ : 0 < dot w z - r*B*‖z‖ := by linarith [mul_pos hr hb]
    obtain ⟨n,hn⟩ := exists_nat_gt (R/(dot w z-r*B*‖z‖))
    have ht := (div_lt_iff₀ h₀).mp hn
    have hm := (tangent d).smul_mem (n:ℝ) hz'
    refine ⟨(n:ℝ) • z,Submodule.smul_mem _ _ hz,?_⟩
    have hv' := hB.bound _ hm
    rw [norm_smul,Real.norm_natCast] at hv'
    rw [hv _ hm,dot_smul]
    linarith only [ht,mul_le_mul_of_nonneg_left hv' hr.le]
  · intro x hx u hu h0
    rw [hv _ hx,hv _ (C.drift_mem hS.1 hx u)]
    linarith only [H.grows _ hx _ hu h0,mul_le_mul_of_nonneg_left (hB.step _ hx u) hr.le,
      mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ l1 u from taxicab_nonneg u)]

theorem Direction.test (H : C.Direction D β w a) (h : C.Singular D) (hS : D.Standard) :
    ∃ g K, ValueLip g K ∧ ∀ x ∈ tangent d, ∀ u ∈ C.actions β x,
      dot (C.cost D (C.endpoint D β)) u = 0 →
        g x < C.smooth D g (C.drift D x u) := by
  obtain ⟨f,K,r,hr,hf,h0,hz,he⟩ := H.expand hS
  let A := |β| + K*C.firstNoise D
  let R := K*(A/r)
  let g := fun x => max (f x-R) 0
  have hg : ValueLip g K := by
    refine ⟨hf.pos,?_⟩
    intro x y
    exact (abs_max_sub_max_le_abs _ _ _).trans ((hf.sub_const R).bound _ _)
  have hp (y : V d) : 0 < C.smooth D g y := by
    obtain ⟨z,hm,hv⟩ := hz (R+K*‖y‖)
    have hb := abs_le.mp (hf.bound (y+z) z)
    rw [add_sub_cancel_right] at hb
    apply h.positive_test hS.1 (g := fun z => g (y+z)) (hg.cont.comp (continuous_const.add continuous_id))
      (hg.shift C D y) (fun _ => le_max_right _ _) hm
    exact lt_max_of_lt_left (by linarith)
  refine ⟨g,K,hg,?_⟩
  intro x hx u hu hu'
  let y := C.drift D x u
  rcases le_or_gt (f x) R with hx'|hx'
  · rw [show g x = 0 from max_eq_right (sub_nonpos.mpr hx')]
    exact hp _
  have hb := (le_abs_self _).trans (hf.bound x 0)
  rw [h0,sub_zero,sub_zero] at hb
  have hh : A < ‖x‖*r :=
    (div_lt_iff₀ hr).mp (lt_of_mul_lt_mul_left (hx'.trans_le hb) hf.pos)
  have ht : -(K*C.firstNoise D) ≤ C.smooth D g y - g y :=
    (abs_le.mp (hg.smooth_error C D y)).1
  have hu₁ : f y - R ≤ g y := le_max_left _ _
  have hu₂ : f x+r*‖x‖-|β| ≤ f y := he x hx u hu hu'
  rw [show g x = f x - R from max_eq_left (sub_nonneg.mpr hx'.le)]
  change _ < C.smooth D g y
  unfold A at hh
  linarith only [ht,hh,hu₁,hu₂]

end Cut
end Whittle
