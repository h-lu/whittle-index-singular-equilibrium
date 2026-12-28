/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SignedPrice

/-! # Aperiodicity excludes zero variance of the budget functional -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {w : V d}

theorem Represents.poisson (hw : C.Represents D w) (h : C.Singular D) (hS : D.Standard)
    (i : State d) :
    w i - dot (D.row i (C.high i)) w = C.H i - C.q := by
  have hx := h.1.simplex.cat_mem i
  have hd := (tangent d).sub_mem hx (C.A_mem hS.1 hx)
  have he := hw _ hd
  have hh := (C.resolvent_iff hS hd _).mpr ⟨hx,rfl⟩
  have hi : C.A D (e i) = D.row i (C.high i) := by
    ext j
    simp [A_apply,e_apply,ite_mul]
  rw [psi,← hh,dot_sub,dot_e,h.H,map_sub,h.A,hi,
    sub_sub_sub_cancel_right,dot_sub,dot_e,dot_comm w] at he
  exact he.symm

theorem Singular.degenerate_row (h : C.Singular D) (hS : D.Standard)
    (he : dot w (linear (C.cov D) w) = 0)
    {i j : State d} (hp : 0 < D.P (C.high i) i j) :
    w j = dot (D.row i (C.high i)) w := by
  rw [cov,linear_sum,dot_sum] at he
  simp only [linear_smul,dot_smul] at he
  have ht := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (h.1.simplex.1 i) (psd_quad (hS.1.2 i (C.high i)).cat_psd w))).mp he i (mem_univ _)
  have hz := (psd_ker (hS.1.2 i (C.high i)).cat_psd).mp
    ((mul_eq_zero.mp ht).resolve_left (h.1.pos hS.1 hS.2.1 i).ne')
  have hc := cat_apply (D.row i (C.high i)) w j
  rw [hz,PiLp.zero_apply] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left hp.ne')

theorem Represents.variance (hw : C.Represents D w) (h : C.Singular D) (hS : D.Standard) :
    0 < dot w (linear (C.cov D) w) := by
  refine (psd_quad (h.cov_psd hS.1) w).lt_of_ne (fun h₀ => ?_)
  let Q := Arm.single hS.1 C.high
  have hd (n : ℕ) (i j) (hp : 0 < (Q.mat^n) i j) :
      ∃ a : ℕ, w j-w i = n*C.q-a := by
    induction n generalizing i with
    | zero =>
      have hij : i = j := by
        by_contra hh
        simp [hh] at hp
      exact ⟨0,by simp [hij]⟩
    | succ n ih =>
      rw [pow_succ',Matrix.mul_apply] at hp
      obtain ⟨k,_,hk⟩ := (sum_pos_iff_of_nonneg
        (fun k _ => mul_nonneg (Q.nonneg i k) (Q.powers_nonneg n k j))).mp hp
      have h₁ := pos_of_mul_pos_left hk (Q.powers_nonneg ..)
      have h₂ := pos_of_mul_pos_right hk (Q.nonneg ..)
      obtain ⟨a,ha⟩ := ih _ h₂
      have he := hw.poisson h hS i
      rw [← h.degenerate_row hS h₀.symm (i := i) (j := k) h₁] at he
      cases hi : C.high i
      · simp [Cut.H,hi,bit] at he
        exact ⟨a,by push_cast; linarith⟩
      · simp [Cut.H,hi,bit] at he
        exact ⟨a+1,by push_cast; linarith⟩
  obtain ⟨n,_,hp⟩ := hS.2.1.positive hS.1 C.high
  obtain ⟨a,ha⟩ := hd n C.j C.j (hp _ _)
  obtain ⟨b,hb⟩ := hd (n+1) C.j C.j (Q.positive_succ hp _ _)
  rw [Nat.cast_add,Nat.cast_one] at hb
  have hab : a < b := by
    have ht : (a:ℝ) < b := by linarith [h.1.1]
    exact_mod_cast ht
  have ht : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  linarith [h.1.2.1]

end Cut
end Whittle
