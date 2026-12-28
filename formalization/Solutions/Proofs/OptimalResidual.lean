/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondEquality

/-! # The first moment and mean Bellman residual of each finite optimal occupation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R K M : ℝ} {b : Budget}
    {ρ : PMF (Pair d)}

namespace Cut

def scaledResidual (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget) (z : Pair d) :=
  C.residual D ν (b.beta C.q) (C.X b z.1) (C.U b z.1 z.2)

theorem mean_residual (C : Cut d) (hD : D.Stochastic) (hρ : D.StationaryOccupation b ρ)
    (hk : ∀ m l, Feasible b m l → C.Kept D ν b m l M) :
    (∫ z, C.scaledResidual D ν b z ∂ρ.toMeasure) ≤
      (∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂ρ.toMeasure) -
      C.JOpt D ν (b.beta C.q) +
      M*b.t*∫ z, size (C.X b z.1) (C.U b z.1 z.2) ∂ρ.toMeasure := by
  have ha : (∫ z, C.scaledResidual D ν b z ∂ρ.toMeasure) ≤
      ∫ z, dot (C.cost D ν) (C.U b z.1 z.2) - C.JOpt D ν (b.beta C.q) +
        M*b.t*size (C.X b z.1) (C.U b z.1 z.2) ∂ρ.toMeasure := by
    apply hρ.compare_drift (fun m => C.v D ν (b.beta C.q) (C.X b m)) (-1)
    intro m l hf
    have ht := (hk m l hf).1.trans (hk m l hf).2
    rw [Trial.next_test C hD hf]
    dsimp only [scaledResidual,residual,objective]
    linarith only [ht]
  rwa [integral_add (hρ.onSet.integrable _) (hρ.onSet.integrable _),
    integral_sub (hρ.onSet.integrable _) (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at ha

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν .optimum)
include H

theorem optimal_cost (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ law, D.StationaryOccupation b law →
        (∃ ι, (∫ z, countReward D b z.1 z.2 ∂law.toMeasure) = D.hard b ι) →
        (∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂law.toMeasure) -
        C.JOpt D ν (b.beta C.q) ≤ A*b.t := by
  obtain ⟨n,hn⟩ := H.2.1.strict_window H.1 H.2.2.2 R
  obtain ⟨A,hA,k,hk⟩ := H.2.1.opt_quadratic H.1 H.2.2.2 H.2.2.1 R hR
  refine ⟨A,hA,max n k,?_⟩
  rintro b hb hw law hl ⟨ι,hι⟩
  obtain ⟨hn',hk'⟩ := max_le_iff.mp hb
  have ht := (div_eq_iff b.t_pos.ne').mp
    (H.2.1.occupation_loss H.1 (Cut.Strict.mem H.2.2.2) (hn b hn' hw) hl)
  rw [hι] at ht
  have he := (abs_le.mp (hk b hk' hw ι)).2
  rw [Arm.lossOpt,Cut.leadOpt,ht] at he
  apply le_of_mul_le_mul_right _ b.t_pos
  linarith only [he]

theorem optimal_residual (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ law, D.StationaryOccupation b law →
        (∃ ι, (∫ z, countReward D b z.1 z.2 ∂law.toMeasure) = D.hard b ι) →
        (∫ z, C.scaledResidual D ν b z ∂law.toMeasure) ≤ M*b.t := by
  have hS := H.1
  have h := H.2.1
  have hs : C.Strict D ν := H.2.2.2
  obtain ⟨A,hA,n,ha⟩ := H.optimal_cost hR
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨B,S⟩ := C.stable hS
  obtain ⟨a,ha',he⟩ := hs.coercive
  obtain ⟨P,hP,hp⟩ := Proofs.finiteLower d D C ν hS h hs R hR
  have hB := zero_lt_one.trans_le S.one
  have hm := meanBound_pos hS.1.1
  have hc := T.topCost_pos hR.le
  let L := 1 + B*meanBound d + (1+B)*((T.topCost R+A)/a)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨A+P*L,by positivity,n,?_⟩
  intro b hb hw law hl ho
  have hv := ha b hb hw law hl ho
  have ht := b.t_pos
  have hu : a * (∫ z, l1 (C.U b z.1 z.2) ∂law.toMeasure) ≤
      ∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂law.toMeasure := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hl.onSet.integrable _) (hl.onSet.integrable _)
      (hl.feasible.mono fun _ hf => (he _ _ _ (h.U_mem hf)).2)
  have hu' : (∫ z, l1 (C.U b z.1 z.2) ∂law.toMeasure) ≤ (T.topCost R + A)/a := by
    rw [le_div_iff₀ ha',mul_comm]
    linarith only [hu,hv,(T.opt_bound h hS hs hw).2,mul_le_of_le_one_right hA.le b.t_le_one]
  have hh : (∫ z, size (C.X b z.1) (C.U b z.1 z.2) ∂law.toMeasure) ≤ L :=
    (S.size_occupation h hS.1 hl).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hu' (by positivity)) _)
  refine (C.mean_residual hS.1 hl (hp b hw).2).trans ?_
  rw [add_mul,mul_right_comm P L]
  exact add_le_add hv (mul_le_mul_of_nonneg_left hh (by positivity))

end Support.BranchData
end Whittle
