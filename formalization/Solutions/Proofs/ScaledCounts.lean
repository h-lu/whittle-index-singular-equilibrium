/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Resolvent

/-! # Scaling the state and the signed action imbalance -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ}

theorem Budget.t_sq (b : Budget) : b.t^2 = (b.N : ℝ)⁻¹ := by
  rw [Budget.t,inv_pow,Real.sq_sqrt b.N_real.le]

theorem Budget.t_mul_beta (b : Budget) (q : ℝ) : b.t * b.beta q = b.alpha - q := by
  linarith [b.alpha_eq q]

theorem Budget.beta_eq (b : Budget) (q : ℝ) : b.beta q = b.t⁻¹ * (b.alpha - q) := by
  rw [← b.t_mul_beta,inv_mul_cancel_left₀ b.t_pos.ne']

namespace Cut
variable {D : Arm d} {C : Cut d} {b : Budget} {m l : Counts d}

theorem t_X (C : Cut d) (b : Budget) (m : Counts d) :
    b.t • C.X b m = proportions b m - C.p := smul_inv_smul₀ b.t_pos.ne' _

theorem restore (C : Cut d) (b : Budget) (m : Counts d) :
    C.p + b.t • C.X b m = proportions b m := by rw [C.t_X,add_sub_cancel]

theorem Singular.X_mem (h : C.Singular D) (hm : ValidCounts b m) :
    C.X b m ∈ tangent d := Submodule.smul_mem _ _ (hm.simplex.tangent_sub h.1.simplex)

theorem changes_le (C : Cut d) (hl : ∀ i, l i ≤ m i) (i) :
    C.changes m l i ≤ m i := by
  unfold changes
  split
  · omega
  · exact hl i

theorem U_cap (C : Cut d) (b : Budget) (hl : ∀ i, l i ≤ m i) (i) :
    b.t * C.U b m l i ≤ proportions b m i := by
  rw [U,vec_apply,← mul_assoc,← sq,b.t_sq,← div_eq_inv_mul,proportions,vec_apply]
  exact div_le_div_of_nonneg_right (by exact_mod_cast C.changes_le hl i) b.N_real.le

theorem U_nonneg (C : Cut d) (b : Budget) (m l : Counts d) (i) :
    0 ≤ C.U b m l i :=
  mul_nonneg b.t_pos.le (Nat.cast_nonneg _)

theorem U_lattice (C : Cut d) (b : Budget) (m l : Counts d) (i) :
    C.U b m l i / b.t = (C.changes m l i : ℝ) := by
  rw [U,vec_apply,mul_div_cancel_left₀ _ b.t_pos.ne']

theorem Singular.signed_X (h : C.Singular D) (b : Budget) (m : Counts d) :
    b.t * (b.beta C.q - dot C.H (C.X b m)) = b.alpha - dot C.H (proportions b m) := by
  rw [mul_sub,b.t_mul_beta,← dot_smul,C.t_X,dot_sub,h.H]
  ring

theorem U_balance (C : Cut d) (b : Budget) (hl : ∀ i, l i ≤ m i) :
    b.t * dot C.s (C.U b m l) = ((∑ i, l i : ℕ) : ℝ) / b.N - dot C.H (proportions b m) := by
  rw [← dot_smul,← C.changed_scaled b (m,l),dot,dot,Nat.cast_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [C.changed_eq]
  cases hi : C.high i <;>
    norm_num [changes,H,s,bit,hi,natReal,proportions,Nat.cast_sub (hl i)]
  ring

theorem Singular.U_iff (h : C.Singular D) (hm : ValidCounts b m) (hl : ∀ i, l i ≤ m i) :
    C.U b m l ∈ C.actions (b.beta C.q) (C.X b m) ↔ Feasible b m l := by
  change ((∀ i, 0 ≤ C.U b m l i) ∧ _) ↔ _
  rw [and_iff_right (C.U_nonneg _ _ _),← mul_right_inj' b.t_pos.ne',
    C.U_balance b hl,h.signed_X,sub_left_inj,Budget.alpha,div_left_inj₀ b.N_real.ne',Nat.cast_inj]
  exact ⟨fun he => ⟨hm,hl,he⟩,fun he => he.2.2⟩

theorem Singular.U_mem (h : C.Singular D) (hf : Feasible b m l) :
    C.U b m l ∈ C.actions (b.beta C.q) (C.X b m) := (h.U_iff hf.1 hf.2.1).mpr hf

end Cut
end Whittle
