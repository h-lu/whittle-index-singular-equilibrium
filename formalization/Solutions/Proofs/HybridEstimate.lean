/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TaylorScale

/-! # A comparison estimate for second-order sampling before choosing the radius -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Trial
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {R ν : ℝ} {i : Branch}

theorem Trial.PN_law (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (f : V d → ℝ) :
    PN C D b m l f = ∫ z, f (C.drift D (C.X b m) (C.U b m l)+z) ∂xiLaw C D b m l := by
  rw [xiLaw,integral_draw hD]
  simp only [PN,xi,add_sub_cancel,smul_eq_mul]

theorem Trial.hybrid_integral (C : Cut d) (hD : D.Stochastic) (f : V d → ℝ)
    (y : V d) (hi : Integrable (fun z => f (y+z)) (hybrid C D b m l)) :
    (∫ z, f (y+z) ∂hybrid C D b m l) =
      ∫ v, C.smooth D f (y+v) ∂partLaw C D b m l true := by
  have := (part_centered C hD b m l true).1
  let F := fun z : V d × V d => z.1 + z.2
  have hm : Measurable F := by unfold F; fun_prop
  have hj : Integrable (fun z => f (y+F z)) ((C.noise D).prod (partLaw C D b m l true)) :=
    hi.comp_measurable hm
  rw [hybrid,plusLaw,integral_map hm.aemeasurable hi.aestronglyMeasurable,integral_prod_symm _ hj]
  simp only [F,Cut.smooth,add_assoc]
  exact integral_congr_ae (ae_of_all _ fun v => integral_congr_ae
    (ae_of_all _ fun z => by simp only [add_comm z v]))

def CompareAt (f : V d → ℝ) (y : V d) (c L G : ℝ) : Prop :=
  ∀ z ∈ tangent d, ∀ w ∈ tangent d, |f (y+z) - f (y+w)| ≤
    L*(quadWeight z + quadWeight w)*‖z-w‖ + G*(sqWeight c z + sqWeight c w)

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

set_option maxHeartbeats 500000 in
theorem hybrid_estimate (hR : 0 < R) :
    ∃ c A K P : ℝ, 0 < c ∧ 0 ≤ A ∧ 0 < K ∧ 0 < P ∧
    ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let y := C.drift D (C.X b m) (C.U b m l)
      let s := size (C.X b m) (C.U b m l)
      let W := secondBias C D ν (b.beta C.q) i
      y ∈ tangent d ∧ 1+‖y‖ ≤ K*s ∧ (∀ z, |W z| ≤ A*(1+‖z‖)^2) ∧
      ∀ L G, 0 ≤ L → 0 ≤ G → CompareAt W y c L G →
        |PN C D b m l W - C.smooth D W y| ≤ P*(L*(b.t*s)+G+b.t*s^3) := by
  obtain ⟨c,M,B,hc,hM,hB,hr⟩ := hybrid_bound H.2.1 H.1
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  obtain ⟨A,hA,ha⟩ := H.second_growth hR
  obtain ⟨Q,hQ,hq⟩ := ((H.second_jets hR).raise (show growth i ≤ 2 by cases i <;> decide)).bound 2
  let V₀ := 2*quadFactor c M*B
  let U := Q*K^2*momentConstant d 1 2
  have hv : 0 ≤ V₀ := by unfold V₀ quadFactor; positivity
  have hu : 0 ≤ U := by
    have := moment_pos H.1.1.1 1 2
    unfold U
    positivity
  let P := V₀+2*M+U
  refine ⟨c,A,K,P,hc,hA,hK,by unfold P; positivity,?_⟩
  intro b hb m l hf
  let s := size (C.X b m) (C.U b m l)
  let y := C.drift D (C.X b m) (C.U b m l)
  let W := secondBias C D ν (b.beta C.q) i
  have hW (z) : |W z| ≤ A*(1+‖z‖)^2 :=
    (ha _ hb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by simp) (show growth i ≤ 2 by cases i <;> decide)) hA)
  refine ⟨C.drift_mem H.1.1 (H.2.1.X_mem hf.1) _,hk _ _,hW,?_⟩
  intro L G hL hG he
  obtain ⟨ht,ht',hp⟩ := hr b m l hf
  have hw := H.second_cont.comp (continuous_const (y := b.beta C.q) |>.prodMk (continuous_id (X := V d)))
  change Continuous W at hw
  have hi := ht.integral hc hw hW hA y
  have hj := ht'.integral hc hw hW hA y
  have h₁ := ht.compare ht' hc hM.le hp hi hj hL hG he
  change |PN C D b m l W - C.smooth D W y| ≤ _
  rw [PN_law C H.1.1]
  rw [hybrid_integral C H.1.1 W y hj] at h₁
  have h₂ := change_two C H.1.1 hf (H.second_smooth (b.beta C.q)) hQ (hq _ hb) y
  have hs : 0 < s := size_pos _ _
  have h₃ := moment_pos H.1.1.1 1 2
  have ht₀ := b.t_pos
  have hd : 1+‖y‖ ≤ K*s := hk _ _
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) hQ)
    (show 0 ≤ momentConstant d 1 2*(b.t*s) by positivity)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ (h₂.trans h₄)).trans ?_)
  change 2*(L*(quadFactor c M*(B*b.t*s))+G*M)+Q*(K*s)^2*(momentConstant d 1 2*(b.t*s)) ≤
    P*(L*(b.t*s)+G+b.t*s^3)
  rw [mul_add P, mul_add P]
  have hp₁ : V₀ ≤ P := by unfold P; linarith
  have hp₂ : 2*M ≤ P := by unfold P; linarith
  have hp₃ : U ≤ P := by unfold P; linarith
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hp₁ (by positivity))
    (mul_le_mul_of_nonneg_right hp₂ hG)) (mul_le_mul_of_nonneg_right hp₃ (by positivity)))
  unfold V₀ U
  exact le_of_eq (by ring)

end Support.BranchData
end Whittle
