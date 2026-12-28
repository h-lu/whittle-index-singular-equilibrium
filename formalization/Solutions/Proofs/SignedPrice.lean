/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalEquation

/-! # The signed endpoint drift and the linear extension of the budget functional -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x u w : V d} {ν β : ℝ}

def orientation (β : ℝ) : ℝ := if 0 ≤ β then 1 else -1

def endpoint (C : Cut d) (D : Arm d) (β : ℝ) : ℝ :=
  if 0 ≤ β then D.index C.ell else D.index C.j

theorem Singular.endpoint_mem (h : C.Singular D) (hS : D.Standard) (β : ℝ) :
    C.endpoint D β ∈ C.prices D := by
  unfold endpoint
  split
  · exact h.ell_price hS
  · exact h.j_price hS

theorem orientation_mul (β : ℝ) : orientation β * β = |β| := by
  unfold orientation
  split
  · rw [one_mul,abs_of_nonneg ‹_›]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]

theorem orientation_square (β : ℝ) : orientation β * orientation β = 1 := by
  unfold orientation
  split <;> norm_num

theorem endpoint_zero (C : Cut d) (D : Arm d) (β : ℝ) : C.k D (C.endpoint D β) β = 0 := by
  unfold endpoint k
  split
  · simp [max_eq_right (neg_nonpos.mpr ‹_›)]
  · simp [max_eq_right (le_of_not_ge ‹_›)]

theorem Strict.endpoint_diff (hs : C.Strict D ν) (β : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ D.index C.j-D.index C.ell ∧ ν-C.endpoint D β = s*orientation β := by
  have h₁ := hs.1.1
  have h₂ := hs.1.2
  unfold endpoint orientation
  split
  · exact ⟨ν-D.index C.ell,by linarith,by linarith,by ring⟩
  · exact ⟨D.index C.j-ν,by linarith,by linarith,by ring⟩

theorem Strict.free_sign (hs : C.Strict D ν) (h : C.Singular D) (hS : D.Standard) (β : ℝ)
    (i) (he : C.cost D (C.endpoint D β) i = 0) : 0 < orientation β * gamma C D i := by
  obtain ⟨s,hp,_,hd⟩ := hs.endpoint_diff β
  have hc := h.cost_diff hS (h.endpoint_mem hS β) hs.mem i
  rw [he,sub_zero,hd,mul_assoc] at hc
  exact pos_of_mul_pos_right (hc ▸ hs.2 i) hp.le

theorem Strict.free_bound (hs : C.Strict D ν) (h : C.Singular D) (hS : D.Standard) :
    ∃ a : ℝ, 0 < a ∧ ∀ β x u, u ∈ C.actions β x →
      dot (C.cost D (C.endpoint D β)) u = 0 → a*l1 u ≤ orientation β * dot (gamma C D) u := by
  obtain ⟨b,hb,hc⟩ := hs.minimum
  have ht := sub_pos.mpr (hs.1.1.trans hs.1.2)
  refine ⟨b/(D.index C.j-D.index C.ell),by positivity,?_⟩
  intro β x u hu he
  obtain ⟨s,hp,hs',hd⟩ := hs.endpoint_diff β
  have hg : C.cost D ν - C.cost D (C.endpoint D β) = (ν-C.endpoint D β) • gamma C D := by
    ext i
    exact h.cost_diff hS (h.endpoint_mem hS β) hs.mem i
  have hh := congrArg (dot u) hg
  rw [dot_sub,dot_smul,dot_comm u,dot_comm u,dot_comm u,he,sub_zero,hd,mul_assoc] at hh
  have ha := cost_lower hu hc
  rw [hh] at ha
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (mul_nonneg hb.le (taxicab_nonneg u)) hp hs').trans
    ((div_le_iff₀ hp).mpr (by rw [mul_comm _ s]; exact ha))

def Represents (C : Cut d) (D : Arm d) (w : V d) :=
  ∀ x ∈ tangent d, psi C D x = dot w x

theorem representation (C : Cut d) (hS : D.Standard) : ∃ w, C.Represents D w := by
  obtain ⟨z,hz⟩ := (Arm.rule_pair hS.1 hS.2.1 0 C.high).exists
  obtain ⟨y,hy⟩ := (Arm.rule_pair hS.1 hS.2.1 1 C.high).exists
  refine ⟨z.2-y.2,?_⟩
  intro x hx
  have he := bias_change (C := C) hS (ν := 0) (ξ := 1) (z := z) (z' := y) hz hy hx
  rw [dot_comm,dot_sub]
  linarith

theorem Represents.drift (hw : C.Represents D w) (hS : D.Standard) (hx : x ∈ tangent d)
    (hu : u ∈ C.actions β x) :
    dot w (C.drift D x u) = dot w x - β + dot (gamma C D) u := by
  rw [C.gamma_drift hS hx hu,hw _ ((tangent d).sub_mem (C.drift_mem hS.1 hx u) hx),dot_sub]
  ring

theorem Represents.signed (hw : C.Represents D w) (hS : D.Standard) (hx : x ∈ tangent d)
    (hu : u ∈ C.actions β x) (z : V d) :
    orientation β * dot w (C.drift D x u + z) =
      orientation β * dot w x - |β| + orientation β * dot (gamma C D) u +
      orientation β * dot w z := by
  rw [dot_add,hw.drift hS hx hu,← orientation_mul]
  ring

end Cut

theorem Proofs.signedDrift : SignedDriftGoal := by
  intro d D C ν hS h hs
  obtain ⟨a,ha,he⟩ := hs.free_bound h hS
  obtain ⟨w,hw⟩ := C.representation hS
  refine ⟨a,ha,?_⟩
  intro β σ price scalar x hx u hu hz
  refine ⟨he _ _ _ hu hz,?_⟩
  intro z hm
  unfold scalar
  rw [hw _ ((tangent d).add_mem (C.drift_mem hS.1 hx u) hm),hw _ hx,hw _ hm]
  exact hw.signed hS hx hu z

end Whittle
