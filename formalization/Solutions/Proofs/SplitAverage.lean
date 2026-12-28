/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RateSplit

/-! # Integration of the local discrepancy over an optimal occupation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Transfer
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R a B K δ M : ℝ}
  {b : Budget} {p : PMF (Pair d)}

theorem TailSplit.Decomposition.average (h : TailSplit.Decomposition C b p a M)
    (hp : D.StationaryOccupation b p) (hM : 0 < M) (hK : 0 < K) (hB : 0 < B)
    (hδ : δ ≤ 1) (g : Pair d → ℝ)
    (hg : ∀ m l, Feasible b m l → ∀ y z : ℝ, 0 ≤ z → size (C.X b m) (C.U b m l) ≤ y+z →
      g (m,l) ≤ K*rate δ b.t*exp (a*y^2) + 2*B*b.t*z) :
    (∫ u, g u ∂p.toMeasure) ≤ (K*M+2*B*M)*rate δ b.t := by
  obtain ⟨ρ,_,hρ,hz,hi,hj,ha,hb⟩ := h
  have hf := hp.feasible
  have ht := hp.onSet.integrable g
  rw [← hρ,Measure.fst] at hf ht ⊢
  have ht' : Integrable (fun u => g u.1) ρ := ht.comp_measurable measurable_fst
  have he : ∀ᵐ u ∂ρ, g u.1 ≤
      K*rate δ b.t*exp (a*u.2.1^2) + 2*B*b.t*u.2.2 := by
    filter_upwards [hz,ae_of_ae_map measurable_fst.aemeasurable hf] with u hu hv
    exact hg _ _ hv _ _ hu.2.1 hu.2.2
  rw [integral_map measurable_fst.aemeasurable ht.aestronglyMeasurable]
  have hu := b.t_pos
  have hv := rate_pos δ hu
  refine (integral_mono_ae ht' ((hi.const_mul _).add (hj.const_mul _)) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_
  rw [add_mul,mul_right_comm K,show 2*B*b.t*(M*b.t) = 2*B*M*b.t^2 by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sq_le_rate hu b.t_le_one hδ)
    (by positivity))

namespace Support.BranchData

theorem optimal_average (H : BranchData C D ν .optimum) (hR : 0 < R) :
    ∃ δ L : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < L ∧ ∃ n : ℕ, ∀ b : Budget, n ≤ b.N →
      window C.q R b → ∀ p, D.StationaryOccupation b p →
      (∃ ι, (∫ u, countReward D b u.1 u.2 ∂p.toMeasure) = D.hard b ι) →
        -(L*rate δ b.t) ≤ ∫ u, discrepancyN C D ν .optimum b u.1 u.2 ∂p.toMeasure := by
  obtain ⟨A,c,_,hA,hc,he⟩ := Proofs.residual _ _ _ _ _ H R hR
  obtain ⟨a,M,ha,hM,n,hp⟩ := Proofs.optimalTails _ _ _ _ H R hR
  obtain ⟨δ,K,hd,hd',hK,hg⟩ := splitting hA hA hc ha
  refine ⟨δ,K*M+2*A*M,hd,hd',by positivity,n,?_⟩
  intro b hn hw p hs ho
  have hu : TailSplit.Decomposition C b p a M := (hp b hn hw p hs ho).2
  rw [neg_le,← integral_neg]
  apply hu.average hs hM hK hA hd'
  intro m l hf y z hz hsz
  obtain ⟨hl,hr⟩ := (he b hw m l hf).2 rfl
  apply hg _ b.t_pos b.t_le_one _ _ _ _ hz hsz
  · linarith only [(abs_le.mp hl).1,H.residual_pos (H.2.1.X_mem hf.1) (H.2.1.U_mem hf)]
  intro r h
  rw [radiusError_eq]
  exact neg_le.mp (hr r h).1

end Support.BranchData
end Whittle
