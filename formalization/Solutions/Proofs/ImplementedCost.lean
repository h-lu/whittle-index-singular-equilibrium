/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AdjustedCosts

/-! # Sharp order bound under a single implementation for all initial distributions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R r c M : ℝ} {h : ℕ} {T : Table d}
    {σ : Selector d} {b : Budget} {π : TimedLaw d}

theorem Support.TimedInvariant.loss (H : TimedInvariant C D b r h T π)
    (hs : C.Singular D) (hS : D.Standard) (hp : ν ∈ C.prices D)
    (hv : ValidTable C b σ r h T) (he : C.ExactValue D ν b) :
    D.relaxed b.alpha - (∫ z, countReward D b z.2 (T z.1 z.2) ∂π.toMeasure)
      - b.t*C.leadOpt D ν (b.beta C.q) =
      b.t*((∫ z, C.adjustedCost D ν b (z.2,T z.1 z.2) ∂π.toMeasure)
        - C.JOpt D ν (b.beta C.q)) := by
  obtain ⟨p,hp',hg⟩ := H.project hv
  have ha := hp'.adjust (fun m => C.v D ν (b.beta C.q) (C.X b m))
    (fun z => dot (C.cost D ν) (C.U b z.1 z.2))
  have ht := (div_eq_iff b.t_pos.ne').mp (hs.occupation_loss hS hp he hp')
  rw [← hg (fun z => countReward D b z.1 z.2),← hg (C.adjustedCost D ν b),
    ht,Cut.leadOpt]
  change (∫ z, C.adjustedCost D ν b z ∂p.toMeasure) = _ at ha
  rw [ha]
  ring

namespace Cut
theorem TrackingData.implemented (Q : C.TrackingData D ν) (H : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (hR : 0 < R) :
    ∃ P r : ℝ, 0 < P ∧ 0 < r ∧ ∃ k n : ℕ, C.ReturnBlock D k ∧
      ∀ b, n ≤ b.N → window C.q R b → C.ExactValue D ν b →
      ∀ σ, C.Selects D ν (b.beta C.q) σ →
      C.Achieves D b σ r k (fun l => l - b.t*C.leadOpt D ν (b.beta C.q) ≤
        P*b.t^((1:ℝ)+C.kappa D)) := by
  obtain ⟨A,B,hA,hB,he⟩ := Q.finite_error H hS hs
  obtain ⟨_,_,K,_,_,hK,_,_,hk⟩ := Q.drift H hS hs hR
  obtain ⟨c,M,r,hc,hM,hr,k,n,ht,hp⟩ := Proofs.returnTail d D C ν hS H hs R hR
  let U := (1+1/c)*M
  let V := (d:ℝ)+M*(1/c)*((1+K)*4)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨1+(A*U+B*V),r,by positivity,hr,k,n,ht,?_⟩
  intro b hn hw hi σ hσ
  obtain ⟨⟨T,hT⟩,hb⟩ := hp b hn hw σ hσ
  obtain ⟨π,hπ,_,ho⟩ := Proofs.tableRealization d D C hS H b σ r k T ht.1 hT
  refine ⟨π,hπ,?_⟩
  intro ι
  obtain ⟨ρ,hρ,hl⟩ := ho ι
  obtain ⟨hf,hj⟩ := hb T hT ρ hρ
  have hn' (x) (hx : x ∈ tangent d) : ‖σ x‖ ≤ K*(1+‖x‖) :=
    ((hk _ hw).minimizer hx (hσ.2 x hx)).2
  have hu := hρ.mean_size hc hj
  have hv := hρ.mean_distance H hc hM hK.le hT hσ hn' hf
  have hg := hρ.control_cost hT hA hB (fun m l h => he b m l h σ hσ) hu hv hV
  have hz : D.upper π ι = ∫ z, countReward D b z.2 (T z.1 z.2) ∂ρ.toMeasure := hl.limsup_eq
  rw [hz]
  refine ⟨hl,?_⟩
  dsimp only [U,V]
  rw [hρ.loss H hS hs.mem hT hi,← C.finiteRate_mul]
  have ht' := b.t_pos
  linarith only [mul_le_mul_of_nonneg_left hg ht'.le,
    mul_pos ht' (C.finiteRate_pos D b)]

end Cut
end Whittle
