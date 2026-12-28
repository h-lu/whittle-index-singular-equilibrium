/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TranslationMix
public import Solutions.Proofs.BranchBounds
public import Solutions.Proofs.GaussianMinor

/-! # Propagation of a common lower bound through a prescribed sequence of affine pieces -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y z u v : V d} {β M r R L : ℝ}
  {a : Bool} {w : List Bool} {σ η : Measure (V d)}

def lowerLaw (C : Cut d) (D : Arm d) (β : ℝ) (w : List Bool)
    (r : ℝ) (y : V d) (η : Measure (V d)) :=
  ∀ x, ‖x-y‖ ≤ r → ∀ v ∈ C.variations D w, ‖v‖ ≤ r →
    shiftLaw η (C.propagate D w (x-y) + v) ≤ C.trans D β w.length x

theorem side_mono (hs : C.side β M a y) (h : r ≤ M) : C.side β r a y := by
  cases a <;> exact h.trans hs

theorem signs_mono (hs : C.signs D β M w y) (h : r ≤ M) : C.signs D β r w y := by
  induction w generalizing y with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨hy,z,hz,ht⟩ := hs
    exact ⟨side_mono hy h,z,hz,ih ht⟩

theorem f_bound_same (C : Cut d) (D : Arm d) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β x y, ‖C.f D β x - C.f D β y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨L,hL,hl⟩ := C.f_bound D
  exact ⟨L,hL,fun β x y => by simpa using hl β β x y⟩

theorem noise_diff (C : Cut d) (D : Arm d)
    (hl : ∀ β x y, ‖C.f D β x - C.f D β y‖ ≤ L * ‖x-y‖) (hL : 0 ≤ L)
    (hx : ‖x-y‖ ≤ r) (hu : ‖u‖ ≤ R) {q : V d} (hq : ‖q‖ ≤ 1) (β : ℝ) (z : V d) :
    ‖C.f D β x + (z+u+q) - (C.f D β y + z)‖ ≤ L*r + (R+1) := by
  rw [add_sub_add_comm,show z+u+q-z = u+q by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((hl _ _ _).trans (mul_le_mul_of_nonneg_left hx hL)) ((norm_add_le _ _).trans (add_le_add hu hq)))

theorem shift_step (C : Cut d) (D : Arm d)
    (hr : 0 ≤ r) (hs : C.side β (‖C.H‖*r) a y) (hx : ‖x-y‖ ≤ r)
    (w : List Bool) (z u q v : V d) :
    C.propagate D (a::w) (x-y) + (C.propagate D w u + v) + C.propagate D w q =
      C.propagate D w (C.f D β x + (z+u+q) - (C.f D β y + z)) + v := by
  rw [add_sub_add_comm,show z+u+q-z = u+q by abel,C.branch_sub D hr hs hx,
    propagate,LinearMap.comp_apply,map_add,map_add]
  abel

theorem lowerLaw.cons [SFinite η] {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ v ∈ C.variations D (a::w), ∃ u ∈ C.noiseSpace D, ∃ t ∈ C.variations D w,
      C.propagate D w u + t = v ∧ ‖u‖ ≤ K * ‖v‖ ∧ ‖t‖ ≤ K * ‖v‖)
    (hL : 0 ≤ L) (hl : ∀ β x y, ‖C.f D β x - C.f D β y‖ ≤ L * ‖x-y‖)
    (hr : 0 ≤ r) (hs : C.side β (‖C.H‖*r) a y) (hz : z ∈ C.noiseSpace D)
    (hη : C.lowerLaw D β w (L*r + (K*r+1)) (C.f D β y + z) η)
    (hn : ∀ᵐ q ∂σ, ‖q‖ ≤ 1) (hσ : ∀ t ∈ C.noiseSpace D, ‖t‖ ≤ ‖z‖ + K*r →
      σ.map (t + ·) ≤ C.noise D) :
    C.lowerLaw D β (a::w) r y (mixLaw (C.propagate D w) σ η) := by
  intro x hx v hv hv'
  obtain ⟨u,hu,t,ht,rfl,hu',ht'⟩ := hb v hv
  have hne := hu'.trans (mul_le_mul_of_nonneg_left hv' hK)
  have hnp := ht'.trans (mul_le_mul_of_nonneg_left hv' hK)
  have ha := hσ (z+u) (Submodule.add_mem _ hz hu)
    ((norm_add_le _ _).trans (add_le_add_right hne _))
  apply Measure.le_iff.mpr
  intro s hms
  rw [List.length_cons,shift_mix _ _ _ _ hms]
  refine le_trans ?_ (C.trans_minor D β w.length x hms ha)
  apply lintegral_mono_ae
  filter_upwards [hn] with q hq
  rw [C.shift_step D hr hs hx]
  exact hη _ (C.noise_diff D hl hL hx hne hq β z) t ht
    (by linarith [mul_nonneg hL hr]) s

end Cut
end Whittle
