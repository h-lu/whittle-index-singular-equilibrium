/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TimedSecond

/-! # Two-sided implementation and a lower bound for the unrestricted hard optimum -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Transfer
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ}
variable (H : BranchData C D ν .optimum)
include H

theorem implemented_second (hR : 0 < R) :
    ∃ δ M r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ 0 < r ∧
      ∃ h n : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n ≤ b.N → window C.q R b →
        let β := b.beta C.q
        ∀ σ, C.LinearSelects D ν β σ →
          C.Achieves D b σ r h (fun L =>
            |L - (b.t*C.leadOpt D ν β + b.t^2*C.SOpt D ν β)| ≤ M*b.t^(natReal 2+δ)) := by
  have hs : C.Strict D ν := H.2.2.2
  obtain ⟨n,hn⟩ := H.2.1.strict_window H.1 hs R
  obtain ⟨a,M,r,ha,hM,hr,h,j,hh,he⟩ := Proofs.returnTail d D C ν H.1 H.2.1 hs R hR
  obtain ⟨δ,K,hd,hd',hK,hk⟩ := H.timed_rate hR ha hM
  refine ⟨δ,K,r,hd,hd',hK,hr,h,max n j,hh,?_⟩
  intro b hb hw β σ hσ
  obtain ⟨hn',hj⟩ := max_le_iff.mp hb
  obtain ⟨⟨T,hT⟩,ht⟩ := he b hj hw σ hσ.1
  obtain ⟨π,hπ,_,hi⟩ := Proofs.tableRealization _ _ _ H.1 H.2.1 _ _ _ _ _ hh.1 hT
  refine ⟨π,hπ,?_⟩
  intro ι
  obtain ⟨ρ,hρ,hl⟩ := hi ι
  obtain ⟨hf,hg⟩ := ht T hT ρ hρ
  have hu := hk b hw σ hσ r h T hT ρ hρ hf hg
  have hz : D.upper π ι = ∫ z, countReward D b z.2 (T z.1 z.2) ∂ρ.toMeasure := hl.limsup_eq
  rw [hz]
  refine ⟨hl,?_⟩
  obtain ⟨p,hp,hm⟩ := hρ.project hT
  rw [← hm (fun z => countReward D b z.1 z.2),
    hp.second_loss H.2.1 H.1 hs.mem (hn b hn' hw),abs_mul,abs_of_pos b.t_pos,
    hm (fun z => discrepancyN C D ν .optimum b z.1 z.2),← rate_eq δ b.t_pos,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hu b.t_pos.le

theorem lower_second (hR : 0 < R) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ ∃ n : ℕ, ∀ b : Budget, n ≤ b.N →
      window C.q R b → ∀ ι,
        let β := b.beta C.q
        (-(M*b.t^(natReal 2+δ))) ≤ D.lossOpt b ι -
          (b.t*C.leadOpt D ν β + b.t^2*C.SOpt D ν β) := by
  have hs : C.Strict D ν := H.2.2.2
  obtain ⟨n,hn⟩ := H.2.1.strict_window H.1 hs R
  obtain ⟨δ,K,hd,hd',hK,j,hj⟩ := H.optimal_average hR
  refine ⟨δ,K,hd,hd',hK,max n j,?_⟩
  intro b hb hw ι β
  obtain ⟨hn',hj'⟩ := max_le_iff.mp hb
  obtain ⟨_,_,_,ho⟩ := Proofs.finiteMDP d D H.1.1 b
  obtain ⟨p,hp,hv⟩ := (ho ι).2.2
  have hh := hj b hj' hw p hp ⟨ι,hv.symm⟩
  rw [Arm.lossOpt,hv,hp.second_loss H.2.1 H.1 hs.mem (hn _ hn' hw),
    ← rate_eq δ b.t_pos,mul_left_comm K,← mul_neg]
  exact mul_le_mul_of_nonneg_left hh b.t_pos.le

end Support.BranchData
end Whittle
