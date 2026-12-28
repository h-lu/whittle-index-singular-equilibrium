/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TrialParts
public import Solutions.Proofs.LocalPriority

/-! # The innovation obtained by subtracting the drift from the next counts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support
namespace Trial
variable {d : ℕ} {m l : Counts d} {D : Arm d} {C : Cut d} {b : Budget}

theorem cell_mean (C : Cut d) (D : Arm d) (h : Feasible b m l) (i j : State d) :
    ∑ a, fraction b (m,l) i a * D.P a i j =
      proportions b m i * D.P (C.high i) i j + C.changed b (m,l) i * C.change D i j := by
  have he : ∑ a, fraction b (m,l) i a = proportions b m i := fraction_mass (z := (m,l)) h i
  rw [← he,Fintype.sum_bool,Fintype.sum_bool]
  cases hi : C.high i <;> simp [Cut.changed,Cut.change,hi] <;> ring

theorem scaled_drift (h : C.Singular D) (hf : Feasible b m l) :
    C.p + b.t • C.drift D (C.X b m) (C.U b m l) =
      ∑ i, ∑ a, fraction b (m,l) i a • D.row i a := by
  rw [← h.drift_scale,C.restore,Cut.drift,← C.changed_scaled b (m,l)]
  ext j
  simp only [PiLp.add_apply,Cut.A_apply,Cut.B_apply,vsum_apply,PiLp.smul_apply,smul_eq_mul,
    Arm.row_apply,cell_mean C D hf,sum_add_distrib]

theorem draw_decomp (D : Arm d) (b : Budget) (y : Draws m l) :
    b.t • centered (row D) (fun _ => b.t) (pack m l y) =
      proportions b (destinations y) - ∑ i, ∑ a, fraction b (m,l) i a • D.row i a := by
  ext j
  simp only [centered,Fintype.sum_sigma,pack,Equiv.coe_fn_mk,row,PiLp.smul_apply,
    smul_eq_mul,vsum_apply,PiLp.sub_apply,e_apply,Arm.row_apply]
  simp only [mul_sum,← mul_assoc,← sq,b.t_sq,mul_sub,sum_sub_distrib]
  congr 1
  · simp only [proportions,vec_apply,destinations,Nat.cast_sum,← div_eq_inv_mul,
      ← sum_div,sum_boole,eq_comm]
  · simp only [fraction,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]

theorem xi_packed (h : C.Singular D) (hf : Feasible b m l) (y : Draws m l) :
    xi C D b y = centered (row D) (fun _ => b.t) (pack m l y) := by
  apply smul_right_injective _ b.t_pos.ne'
  dsimp only [xi]
  rw [smul_sub,C.t_X,draw_decomp,← scaled_drift h hf]
  abel

theorem xi_law (h : C.Singular D) (hf : Feasible b m l) :
    xiLaw C D b m l = atoms (law D) (centered (row D) (fun _ => b.t) : Sample m l → V d) :=
  law_eq D (xi_packed h hf)

theorem integral_draw {E G : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (hD : D.Stochastic)
    (f : Draws m l → E) (g : E → G) :
    ∫ y, g y ∂drawLaw D f = ∑ z, D.drawWeight z • g (f z) :=
  atoms.integral (Arm.draw_nonneg hD) f g

theorem xi_step (C : Cut d) (hD : D.Stochastic) (x : Pop d b) (a : Move b) (g : V d → ℝ) :
    (∑ y, D.step x a y * g (C.X b (counts y) -
      C.drift D (C.X b (counts x)) (C.U b (counts x) (activeCounts x a)))) =
      ∫ z, g z ∂xiLaw C D b (counts x) (activeCounts x a) := by
  rw [xiLaw,integral_draw hD]
  exact D.step_draw_test x a (fun k => g (C.X b k -
    C.drift D (C.X b (counts x)) (C.U b (counts x) (activeCounts x a))))

end Trial
end Whittle
