/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondPolicies

/-! # A common remainder for the optimal value and every linear minimizing selector -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ}

theorem Budget.remainder_mono (b : Budget) {A B δ γ : ℝ} (hA : 0 ≤ A) (h : A ≤ B)
    (hd : γ ≤ δ) : A*b.t^(natReal 2+δ) ≤ B*b.t^(natReal 2+γ) :=
  mul_le_mul h (Real.rpow_le_rpow_of_exponent_ge b.t_pos b.t_le_one
    (add_le_add_right hd _)) (Real.rpow_nonneg b.t_pos.le _) (hA.trans h)

theorem Support.BranchData.second_bounds (H : BranchData C D ν .optimum) (hR : 0 < R) :
    ∃ δ M r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ 0 < r ∧
      ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
        let β := b.beta C.q
        let approx := b.t * C.leadOpt D ν β + b.t^2 * C.SOpt D ν β
        let err := M * b.t ^ (natReal 2 + δ)
        (∀ ι, |D.lossOpt b ι - approx| ≤ err) ∧
        ∀ σ, C.LinearSelects D ν β σ →
          C.Achieves D b σ r h (fun L => |L - approx| ≤ err) := by
  obtain ⟨δ,A,hd,hd',hA,n,hn⟩ := H.lower_second hR
  obtain ⟨γ,B,r,hg,_,hB,hr,k,j,hk,hj⟩ := H.implemented_second hR
  refine ⟨min δ γ,max A B,r,lt_min hd hg,(min_le_left _ _).trans hd',
    hA.trans_le (le_max_left _ _),hr,k,max n j,hk,?_⟩
  intro b hb hw β approx err
  obtain ⟨hn',hj'⟩ := max_le_iff.mp hb
  have ha (σ) (hσ : C.LinearSelects D ν β σ) :
      C.Achieves D b σ r k (fun L => |L-approx| ≤ err) := by
    obtain ⟨π,hπ,hp⟩ := hj b hj' hw σ hσ
    refine ⟨π,hπ,fun ι => ⟨(hp ι).1,?_⟩⟩
    exact (hp ι).2.trans (b.remainder_mono hB.le (le_max_right _ _) (min_le_right _ _))
  refine ⟨?_,ha⟩
  obtain ⟨σ,hσ⟩ := H.linear_selector β
  obtain ⟨π,_,hp⟩ := ha σ hσ
  intro ι
  rw [abs_le]
  exact ⟨(neg_le_neg (b.remainder_mono hA.le (le_max_left _ _) (min_le_left _ _))).trans
    (hn _ hn' hw ι),(sub_le_sub_right (sub_le_sub_left (Arm.upper_le_hard H.1.1 π ι) _) approx).trans
      (abs_le.mp (hp ι).2).2⟩

end Whittle
