/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RetainedAverage

/-! # The cubic and covariance contributions for small scaled displacement -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice Trial
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}

theorem Cut.add_correction (C : Cut d) (D : Arm d) (f : V d → ℝ) (x u : V d) :
    let y := C.drift D x u
    C.correction D f x u = keptTerm C D f x u y +
      contract2 (plus C D u) (C.projectedSmooth D f) y / 2 := by
  simp only [correction,cut_cov_sum,contract2_add,keptTerm,natReal]
  push_cast
  ring

theorem Support.BranchData.small_step (H : BranchData C D ν i) (hR : 0 < R) :
    ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 < M ∧ ∀ b : Budget, window C.q R b →
      ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let f := C.bias D ν (b.beta C.q) i
      b.t * size x u ≤ ε →
        |PN C D b m l f - C.smooth D f (C.drift D x u) - b.t*C.correction D f x u| ≤
          M*b.t^2*size x u^s := by
  obtain ⟨ε,M,s,he,hM,hh⟩ := Proofs.addChanges _ _ _ _ _ H R hR
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  have hs := switchMean_pos H.1.1.1
  refine ⟨ε,M*K*switchMean d+2*M,s+1,he,by positivity,?_⟩
  intro b hw m l hf
  dsimp only
  intro ht
  let x := C.X b m
  let u := C.U b m l
  let f := C.bias D ν (b.beta C.q) i
  let y := C.drift D x u
  let p := keptTerm C D f x u
  let g := C.projectedSmooth D f
  let Λ := size x u
  have hΛ : 1 ≤ Λ := size_one _ _
  have hΛ' := zero_lt_one.trans_le hΛ
  have h₀ := b.t_pos
  have hy : y ∈ tangent d := C.drift_mem H.1.1 (H.2.1.X_mem hf.1) _
  obtain ⟨_,ha,_,hb,hp⟩ := hh b hw m l hf ht
  have hi := average_retained H.2.1 H.1.1 hf hy f g p
    (by positivity : 0 ≤ M*b.t^2*Λ^s) (fun a hat => (ha a hat).trans_eq (by
      unfold Λ x u
      ring))
  have hq := abs_le.mp (hi.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hk x u) hs.le) (by positivity)))
  have hq' := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 h₀.le
  have hq'' := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 h₀.le
  have hz := le_mul_of_one_le_right (show 0 ≤ M*b.t^2*Λ^s by positivity) hΛ
  have hg := (H.bias_factor (b.beta C.q)).projected_eq H.2.1 H.1.1 hy
  change |PN C D b m l f - C.smooth D f y - b.t*C.correction D f x u| ≤
    (M*K*switchMean d+2*M)*b.t^2*Λ^(s+1)
  rw [PN_law C H.1.1,← hg,C.add_correction,pow_succ Λ s,abs_le]
  rw [abs_le] at hb
  dsimp only [Λ,p,g,y,f,x,u] at hq hq' hq'' hz ⊢
  constructor <;> linarith only [hq,hq',hq'',hz,hb]

end Whittle
