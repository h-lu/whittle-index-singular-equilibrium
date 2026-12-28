/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ImplementedCost
public import Solutions.Proofs.HardOptimal

/-! # Two-sided finite optimal comparison and a common implementation on every bounded window -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {ν R M : ℝ} {b : Budget}

theorem Singular.strict_window (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (R : ℝ) : ∃ n : ℕ, ∀ b : Budget, n ≤ b.N → window C.q R b → C.ExactValue D ν b := by
  obtain ⟨r,hr,he⟩ := h.exact_value hS (h.positive_strict hS hs)
  obtain ⟨n,hn⟩ := window_local C.q R hr
  exact ⟨n,fun b hb hw => he ν hs.mem b (hn b hb hw)⟩

theorem Singular.opt_lower (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (he : C.ExactValue D ν b)
    (hf : ∀ law, D.StationaryOccupation b law →
      C.JOpt D ν (b.beta C.q) - M*b.t ≤
        ∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂law.toMeasure) (ι : Initial d b) :
    -M*b.t^2 ≤ D.lossOpt b ι - b.t*C.leadOpt D ν (b.beta C.q) := by
  obtain ⟨_,_,_,ho⟩ := Proofs.finiteMDP d D hS.1 b
  obtain ⟨p,hp,hv⟩ := (ho ι).2.2
  have ht := (div_eq_iff b.t_pos.ne').mp (h.occupation_loss hS hs.mem he hp)
  rw [Arm.lossOpt,hv,ht,leadOpt]
  linarith only [mul_le_mul_of_nonneg_left (hf _ hp) b.t_pos.le]

theorem TrackingData.bounds (Q : C.TrackingData D ν) (H : C.Singular D)
    (hS : D.Standard) (hs : C.Strict D ν) (R : ℝ) (hR : 0 < R) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∃ h n₀ : ℕ, C.ReturnBlock D h ∧
      ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
        let first := b.t*C.leadOpt D ν (b.beta C.q)
        let err := M*b.t^((1:ℝ)+C.kappa D)
        (∀ ι, -M*b.t^2 ≤ D.lossOpt b ι - first ∧ D.lossOpt b ι - first ≤ err) ∧
        ∀ σ, C.Selects D ν (b.beta C.q) σ →
          C.Achieves D b σ r h (fun l => l-first ≤ err) := by
  obtain ⟨n,hn⟩ := H.strict_window hS hs R
  obtain ⟨M,hM,hf⟩ := Proofs.finiteLower d D C ν hS H hs R hR
  obtain ⟨P,r,hP,hr,k,j,hk,ht⟩ := Q.implemented H hS hs hR
  refine ⟨max M P,r,hM.trans_le (le_max_left _ _),hr,k,max n j,hk,?_⟩
  intro b hb hw first err
  have he := hn b (le_trans (le_max_left _ _) hb) hw
  have ha (σ : Selector d) (hσ : C.Selects D ν (b.beta C.q) σ) :
      C.Achieves D b σ r k (fun l => l-first ≤ err) := by
    obtain ⟨π,hπ,hp⟩ := ht b (le_trans (le_max_right _ _) hb) hw he σ hσ
    refine ⟨π,hπ,fun ι => ⟨(hp ι).1,?_⟩⟩
    exact (hp ι).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg b.t_pos.le _))
  refine ⟨?_,ha⟩
  intro ι
  refine ⟨(mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left M P))
    (sq_nonneg b.t)).trans (H.opt_lower hS hs he (fun _ hp => ((hf b hw).1 _ hp).2) ι),?_⟩
  obtain ⟨σ,hσ⟩ := (Q.optimal H hS hs (b.beta C.q)).select H hS.1
  obtain ⟨π,_,hp⟩ := ha σ hσ
  exact (sub_le_sub_right (sub_le_sub_left (Arm.upper_le_hard hS.1 π ι) _) first).trans (hp ι).2

end Cut
end Whittle
