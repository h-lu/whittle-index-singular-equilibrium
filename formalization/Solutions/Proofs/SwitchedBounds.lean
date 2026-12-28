/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.KeptJets

/-! # Uniform bounds for adding the changed trials after smoothing -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice Trial
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem switch_smooth (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let g := C.projectedSmooth D (C.bias D ν (b.beta C.q) i)
      let y := C.drift D x u
      |(∫ z, g (y+z) ∂partLaw C D b m l true) - g y -
        b.t*contract2 (plus C D u) g y / 2| ≤ M*b.t^2*(size x u)^3 := by
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  obtain ⟨A,hA,ha⟩ := (H.bias_jets hR).bound 4
  obtain ⟨B,hB,hb⟩ := (H.bias_jets hR).bound 3
  have hm := moment_pos H.1.1.1 2 1
  refine ⟨A*K*momentConstant d 2 1+(d:ℝ)^4*B*K,by positivity,?_⟩
  intro b hw m l hf
  let s := size (C.X b m) (C.U b m l)
  let y := C.drift D (C.X b m) (C.U b m l)
  have hs : 1 ≤ s := size_one _ _
  have hs' := zero_lt_one.trans_le hs
  have ht := b.t_pos
  refine (change_four C H.1.1 hf (H.bias_smooth _) hA (ha _ hw) y).trans ?_
  have h3 := hb _ hw y
  rw [pow_one] at h3
  have hy : 1+‖y‖ ≤ K*s := hk _ _
  have he := mul_le_mul_of_nonneg_left hy hA
  have hd := h3.trans (mul_le_mul_of_nonneg_left hy hB)
  have hl := mul_le_mul_of_nonneg_right he
    (show 0 ≤ momentConstant d 2 1*(b.t*s)^2 by positivity)
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (show 0 ≤ (d:ℝ)*b.t^2*s by positivity))
    (show 0 ≤ (d:ℝ)^3 by positivity)
  refine (add_le_add hl hu).trans ?_
  have hz := le_mul_of_one_le_right
    (show 0 ≤ (d:ℝ)^4*B*K*b.t^2*s^2 by positivity) hs
  dsimp only [s] at hz ⊢
  linarith only [hz]

theorem switch_kept (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let F := keptTerm C D (C.bias D ν (b.beta C.q) i) x u
      let y := C.drift D x u
      |(∫ z, F (y+z) ∂partLaw C D b m l true) - F y| ≤ M*b.t*(size x u)^3 := by
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  obtain ⟨A,hA,ha⟩ := H.kept_jets hR 2
  have hm := moment_pos H.1.1.1 1 1
  refine ⟨A*K*momentConstant d 1 1,by positivity,?_⟩
  intro b hw m l hf
  let s := size (C.X b m) (C.U b m l)
  let y := C.drift D (C.X b m) (C.U b m l)
  have hs : 0 < s := size_pos _ _
  have ht := b.t_pos
  obtain ⟨h,hb⟩ := ha _ hw (C.X b m) (C.U b m l)
  refine (change_two C H.1.1 hf h (mul_nonneg hA hs.le) hb y).trans ?_
  have hy : 1+‖y‖ ≤ K*s := hk _ _
  rw [pow_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (mul_nonneg hA hs.le))
    (show 0 ≤ momentConstant d 1 1*(b.t*s) by positivity)).trans_eq ?_
  unfold s
  ring

end Support.BranchData
end Whittle
