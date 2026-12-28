/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BiasGap

/-! # Restriction to the noise lattice preserves the test estimates uniformly in the shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice
variable {d k : ℕ} {S : Roots d k} {a : V d} {g p : V d → ℝ} {A B K : ℝ}

theorem shift_gap (S : Roots d k) (g : V d → ℝ) (a : V d) (x w : V k) :
    midGap (shifted S g a) w x = midGap g (S.writeMap w) (a+S.writeMap x) := by
  simp only [midGap,shifted,map_add,map_sub,add_assoc,add_sub_assoc]

theorem Ambient.shift_lip (h : Ambient g p A B K) (S : Roots d k) (a : V d) :
    ValueLip (shifted S p a) (K*‖S.writeMap‖) := by
  refine ⟨mul_nonneg h.lip.pos (norm_nonneg _),fun x y => ?_⟩
  refine (h.lip.bound _ _).trans ?_
  rw [add_sub_add_left_eq_sub,← map_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.writeMap.le_opNorm _) h.lip.pos

theorem Ambient.shift_convex (h : Ambient g p A B K) (S : Roots d k) (ha : a ∈ tangent d) :
    ConvexOn ℝ Set.univ (shifted S p a) := by
  refine ⟨convex_univ,fun x _ y _ r s hr hs hrs => ?_⟩
  have hh := h.convex.2 ((tangent d).add_mem ha (S.write_tangent x))
    ((tangent d).add_mem ha (S.write_tangent y)) hr hs hrs
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hrs,one_smul] at hh
  simp only [shifted,map_add,map_smul]
  exact hh

def shiftBound (S : Roots d k) (A B : ℝ) :=
  let D := ‖S.writeMap‖
  let L := D*k
  let F := 1+D
  A*F + A*(2*F+L)*D + B*F*((1+L)*D^2+1)

theorem shiftBound_nonneg (S : Roots d k) (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ shiftBound S A B := by
  dsimp only [shiftBound]
  positivity

theorem Ambient.shape (h : Ambient g p A B K) (ha : a ∈ tangent d)
    (hc : Continuous (shifted S g a)) :
    TestShape (shifted S g a) (shifted S p a) (shiftBound S A B*(1+‖a‖)) (K*‖S.writeMap‖) := by
  let D := ‖S.writeMap‖
  let L := D*k
  let F := 1+D
  have hd : 0 ≤ D := norm_nonneg _
  have hl : 0 ≤ L := by unfold L; positivity
  have hf : 0 ≤ F := by unfold F; positivity
  have hA := h.grow
  have hB := h.coeff
  have h₁ : A*F ≤ shiftBound S A B := le_trans (le_add_of_nonneg_right
    (show 0 ≤ A*(2*F+L)*D by positivity)) (le_add_of_nonneg_right
      (show 0 ≤ B*F*((1+L)*D^2+1) by positivity))
  have h₂ : A*(2*F+L)*D ≤ shiftBound S A B := le_trans (le_add_of_nonneg_left
    (show 0 ≤ A*F by positivity)) (le_add_of_nonneg_right
      (show 0 ≤ B*F*((1+L)*D^2+1) by positivity))
  have h₃ : B*F*((1+L)*D^2+1) ≤ shiftBound S A B := le_add_of_nonneg_left
    (show 0 ≤ A*F + A*(2*F+L)*D by positivity)
  have hh (x) : 1+‖a+S.writeMap x‖ ≤ (1+‖a‖)*F*(1+‖x‖) := by
    have hi : ‖S.writeMap x‖ ≤ D*‖x‖ := S.writeMap.le_opNorm _
    unfold F
    linarith only [hi,norm_add_le a (S.writeMap x),hd,norm_nonneg x,
      mul_nonneg hd (norm_nonneg a),mul_nonneg (norm_nonneg x) (norm_nonneg a),
      mul_nonneg (mul_nonneg (norm_nonneg a) hd) (norm_nonneg x)]
  have hv (w) (hw : ‖w‖ ≤ k) : ‖S.writeMap w‖ ≤ L :=
    (S.writeMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw hd)
  have ht (x) := (tangent d).add_mem ha (S.write_tangent x)
  refine ⟨mul_nonneg (shiftBound_nonneg S hA hB) (by positivity),hc,h.shift_lip _ _,
    h.shift_convex S ha,?_,?_,?_⟩
  · intro x
    refine ((h.bound _ (ht x)).trans (mul_le_mul_of_nonneg_left (hh x) hA)).trans ?_
    rw [show A*((1+‖a‖)*F*(1+‖x‖)) = A*F*(1+‖a‖)*(1+‖x‖) by ring]
    gcongr
  · intro x w hw
    have hx : 1+‖a+S.writeMap (x+w)‖+‖a+S.writeMap x‖ ≤ (2*F+L)*(1+‖a‖)*(1+‖x‖) := by
      rw [map_add,← add_assoc a]
      have he : L ≤ L*(1+‖a‖)*(1+‖x‖) :=
        (le_mul_of_one_le_right hl (by simp)).trans (le_mul_of_one_le_right (by positivity) (by simp))
      linarith only [norm_add_le (a+S.writeMap x) (S.writeMap w),hh x,hv w hw,he]
    refine (h.move _ (ht (x+w)) _ (ht x)).trans ?_
    rw [add_sub_add_left_eq_sub,← map_sub,add_sub_cancel_left]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hx hA) (S.writeMap.le_opNorm _)
      (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity)) (norm_nonneg _))
    unfold D
    exact le_of_eq (by ring)
  intro x w hw
  rw [shift_gap,shift_gap]
  have hp := midGap_nonneg h.convex (S.write_tangent w) (ht x)
  have hu : (1+‖S.writeMap w‖)*‖S.writeMap w‖^2 ≤ (1+L)*D^2*‖w‖^2 := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul (add_le_add le_rfl (hv w hw)) (pow_le_pow_left₀
      (norm_nonneg _) (S.writeMap.le_opNorm _) _) (sq_nonneg _) (by positivity)
  have hi : (1+‖S.writeMap w‖)*‖S.writeMap w‖^2 + midGap p (S.writeMap w) (a+S.writeMap x) ≤
      ((1+L)*D^2+1)*(‖w‖^2 + midGap p (S.writeMap w) (a+S.writeMap x)) := by
    linarith only [hu,sq_nonneg ‖w‖,mul_nonneg (show 0 ≤ (1+L)*D^2 by positivity) hp]
  refine (h.gap _ (ht x) _ (S.write_tangent w)).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (hh x) hB) hi (by positivity) (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end Support.Lattice
end Whittle
