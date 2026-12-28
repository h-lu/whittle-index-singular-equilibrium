/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PhaseVariance

/-! # Propagation of the characteristic-function bound along the output graph -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice
variable {d : ℕ} {C : Cut d} {D : Arm d} {i j : State d}

def deficit (C : Cut d) (D : Arm d) (u : V d) :=
  ∑ l, C.p l * loss (D.row l (C.high l)) u

theorem deficit_pos (h : C.Singular D) (hD : D.Stochastic) (u : V d) : 0 ≤ deficit C D u :=
  sum_nonneg fun l _ => mul_nonneg (h.1.simplex.1 l) (loss_pos (hD.2 l _) _)

theorem deficit_le (h : C.Singular D) (hD : D.Stochastic) (u : V d) :
    deficit C D u ≤ quad (C.cov D) u := by
  rw [quad,Cut.cov,linear_sum,dot_sum]
  simp only [linear_smul,dot_smul]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (loss_le (hD.2 l _) _) (h.1.simplex.1 l)

theorem deficit_entry (hS : D.Standard) (h : C.Singular D) (l : State d)
    (hi : 0 < D.P (C.high l) l i) (u : V d) :
    let p := D.row l (C.high l)
    ‖phase u (e i - p) - single p u‖^2 ≤
      (C.p l * D.P (C.high l) l i)⁻¹ * deficit C D u := by
  have hh := phase_deviation (hS.1.2 l (C.high l)) u i
  rw [le_inv_mul_iff₀ (mul_pos (h.1.pos hS.1 hS.2.1 l) hi),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (h.1.simplex.1 l)).trans ?_
  exact single_le_sum (f := fun j => C.p j * loss (D.row j (C.high j)) u)
    (fun j _ => mul_nonneg (h.1.simplex.1 j) (loss_pos (hS.1.2 j _) _)) (mem_univ l)

theorem two_distances {x y w : ℂ} {a b e : ℝ}
    (h : ‖x-w‖^2 ≤ a*e) (h' : ‖y-w‖^2 ≤ b*e) :
    ‖x-y‖^2 ≤ 2*(a+b)*e := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x w y) 2).trans ?_
  rw [norm_sub_rev w]
  nlinarith only [h,h',sq_nonneg (‖x-w‖-‖y-w‖)]

theorem phase_edge (hS : D.Standard) (h : C.Singular D)
    (he : Relation.EqvGen (adjacent C D) i j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖phase u (e i) - phase u (e j)‖^2 ≤ M * deficit C D u := by
  induction he with
  | rel i j hij =>
    obtain ⟨l,hi,hj⟩ := hij
    have hp := h.1.pos hS.1 hS.2.1 l
    refine ⟨2*((C.p l * D.P (C.high l) l i)⁻¹ + (C.p l * D.P (C.high l) l j)⁻¹),
      by positivity,fun u => ?_⟩
    have ht := two_distances (deficit_entry hS h l hi u) (deficit_entry hS h l hj u)
    rwa [phase_sub,phase_sub,← sub_mul,norm_mul,phase_norm,mul_one] at ht
  | refl i => exact ⟨0,le_rfl,by simp⟩
  | symm i j _ ih =>
    obtain ⟨M,hM,hm⟩ := ih
    exact ⟨M,hM,fun u => by rw [norm_sub_rev]; exact hm _⟩
  | trans i j k _ _ ih ih' =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨N,hN,hn⟩ := ih'
    refine ⟨2*(M+N),by positivity,fun u => two_distances (hm u) ?_⟩
    rw [norm_sub_rev]
    exact hn _

end Support.Lattice
end Whittle
