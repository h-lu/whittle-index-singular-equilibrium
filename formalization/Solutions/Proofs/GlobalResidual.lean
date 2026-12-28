/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LocalExpansion
public import Solutions.Proofs.FiniteComparison

/-! # Uniform linear bound on the perturbation of the first Bellman residual -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {b : Budget} {m l : Counts d}

theorem Trial.PN_count (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l)
    (g : V d → ℝ) :
    PN C D b m l g = countNext D b (fun m => g (C.X b m)) (m,l) := by
  rw [PN_law C hD,next_test C hD hf]

theorem Support.global_difference (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget)
    (m l : Counts d) :
    let β := b.beta C.q
    let x := C.X b m
    let u := C.U b m l
    let W := secondBias C D ν β .optimum
    discrepancyN C D ν .optimum b m l - C.residual D ν β x u =
      (PN C D b m l (C.v D ν β) - C.smooth D (C.v D ν β) (C.drift D x u)) +
      b.t*(PN C D b m l W - W x - S C D ν β .optimum) := by
  dsimp only [discrepancyN]
  rw [PN_combined]
  simp only [combined,Cut.bias,Cut.residual,Cut.objective,J]
  ring

namespace Support.BranchData

theorem global_residual (H : BranchData C D ν .optimum) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      |discrepancyN C D ν .optimum b m l - C.residual D ν (b.beta C.q) x u| ≤
        A*b.t*size x u := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  obtain ⟨P,hP,hp⟩ := H.2.1.finite_lip H.1
  obtain ⟨A,hA,ha⟩ := H.second_growth hR
  obtain ⟨B,hB,hb⟩ := H.S_bound hR
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  simp only [growth,pow_one] at ha
  have hm := meanBound_pos H.1.1.1
  have hT := T.k_nonneg
  let L := A*(1+meanBound d)*K
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨T.K*P+L+A+B+1,by positivity,?_⟩
  intro b hw m l hf
  let β := b.beta C.q
  let x := C.X b m
  let u := C.U b m l
  let W := secondBias C D ν β .optimum
  have ho := T.optimal H.2.1 H.1 H.2.2.2 β
  have he := hp b m l hf _ _ ho.normal.lip ho.normal.factor
  rw [Cut.ranked_rate H.2.2.1,← Trial.PN_count C H.1.1 hf] at he
  have h₁ : |PN C D b m l W| ≤ L*size x u :=
    Trial.PN_growth H.2.1 H.1.1 hf hA (fun z _ => ha _ hw z) hk
  have h₂ : |W x| ≤ A*size x u :=
    (ha _ hw _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hA)
  have h₃ := (hb _ hw).trans (le_mul_of_one_le_right hB (size_one x u))
  dsimp only
  rw [global_difference]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos b.t_pos]
  refine (add_le_add he (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add h₁ h₂)) h₃)) b.t_pos.le)).trans ?_
  dsimp only [x,u]
  linarith only [mul_pos b.t_pos (size_pos (C.X b m) (C.U b m l))]

end Support.BranchData
end Whittle
