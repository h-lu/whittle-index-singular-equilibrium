/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Hoeffding
public import Solutions.Proofs.PriorityMean

/-! # Concentration for heterogeneous, independent categorical draws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Real
namespace Concentration
variable {X : Type*} [Fintype X] {b : Budget} {d : ℕ}

theorem independent_mgf (p g : Fin b.N → X → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    (hb : ∀ i j, |g i j| ≤ 1) (hz : ∀ i, ∑ j, p i j * g i j = 0) (u : ℝ) :
    ∑ y : Fin b.N → X, (∏ i, p i (y i)) *
      exp (u / √b.N * ∑ i, g i (y i)) ≤ exp (u^2 / 2) := by
  let v := u / √b.N
  have hv : (b.N:ℝ) * (v^2 / 2) = u^2/2 := by
    have h := b.N_real
    unfold v
    rw [div_pow,sq_sqrt h.le]
    field_simp
  simp only [mul_sum,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin b.N => X) (fun i j => p i j * exp (v * g i j))]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hp i j) (exp_pos _).le) (fun i _ => bounded_mgf (hp i) (ht i) (hb i) (hz i) v)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,hv]

variable {D : Arm d}

def center (D : Arm d) (x : Pop d b) (a : Move b) :=
  ∑ y, D.step x a y • proportions b (counts y)

theorem center_coord (hD : D.Stochastic) (x : Pop d b) (a : Move b) (k : State d) :
    center D x a k = (∑ i, D.P (act a i) (x i) k) / b.N := by
  simp only [center,vsum_apply,PiLp.smul_apply,smul_eq_mul,proportions,vec_apply,
    mul_div_assoc',← sum_div]
  rw [Arm.step_count_mean hD]
  apply congrArg (· / (b.N : ℝ))
  exact (Grouped.group_sum x a (fun i u => D.P u i k) |>.trans
    (sum_congr rfl fun i _ => sum_congr rfl fun u _ => nsmul_eq_mul _ _)).symm

theorem coord_mgf (hD : D.Stochastic) (x : Pop d b) (a : Move b) (k : State d) (u : ℝ) :
    ∑ y, D.step x a y * exp (u * (√b.N * (proportions b (counts y) - center D x a) k)) ≤
      exp (u^2/2) := by
  let p := fun (i : Fin b.N) j => D.P (act a i) (x i) j
  let g := fun (i : Fin b.N) (j : State d) => (if j = k then 1 else 0) - p i k
  have hb (i j) : |g i j| ≤ 1 := by
    have hs := (hD.2 (x i) (act a i))
    have hl : 0 ≤ p i k := hs.1 k
    have hu : p i k ≤ 1 := hs.coord_le k
    unfold g
    rw [abs_le]
    split <;> constructor <;> linarith
  have hz (i) : ∑ j, p i j * g i j = 0 := by
    have ht : ∑ j, p i j = 1 := hD.total ..
    simp [g,mul_sub,sum_sub_distrib,← sum_mul,ht,mul_ite]
  refine le_trans ?_ (independent_mgf (b := b) p g
    (fun _ _ => hD.nonneg ..) (fun _ => hD.total ..) hb hz u)
  refine le_of_eq (sum_congr rfl fun y _ => congrArg (D.step x a y * ·) (congrArg exp ?_))
  have he : ∑ i, g i (y i) = (counts y k : ℝ) - ∑ i, p i k := by
    simp only [g,sum_sub_distrib,sum_boole,counts]
  rw [he,PiLp.sub_apply,center_coord hD,proportions,vec_apply, ← sub_div]
  unfold p
  have hs := b.sqrt_pos
  have hn := b.N_real
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

end Concentration
end Whittle
