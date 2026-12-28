/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogJordan
public import Solutions.Proofs.ProductChange

/-! # Two-dimensional centered totals for arbitrary allocations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support Support.Logarithmic
namespace LogArm

variable {b : Budget}

abbrev Table (b : Budget) := Fin b.N → State 4 → ℝ
def rows (x : Pop 4 b) (a : Move b) : Table b := fun i => arm.P (act a i) (x i)

theorem rows_ok (x : Pop 4 b) (a : Move b) : Rows (rows x a) :=
  ⟨fun _ _ => stochastic.nonneg ..,fun _ => stochastic.total ..⟩

def obs (j : State 4) : V 2 :=
  vec ![-(if j = 0 then 1 else 0),
    (if j = 1 then 1 else 0) + (if j = 2 then 1 else 0)]

def avg (p : State 4 → ℝ) : V 2 := vec ![-p 0, p 1 + p 2]

def noise (p : Table b) (s : Finset (Fin b.N)) (y : Pop 4 b) :=
  b.t • ∑ i ∈ s, (obs (y i) - avg (p i))

theorem noise_id (x y : Pop 4 b) (a : Move b) :
    noise (rows x a) univ y = b.t⁻¹ • (xy (comp y) - xy (Concentration.center arm x a)) := by
  have hb := b.sqrt_pos
  have hn := b.N_real
  ext k
  fin_cases k <;>
    simp [noise,obs,avg,vsum_apply,shortage,comp,proportions,
      Concentration.center_coord stochastic,rows,sum_sub_distrib,sum_add_distrib,sum_boole,
      counts,Budget.t] <;> field_simp <;> rw [Real.sq_sqrt hn.le] <;> ring

theorem avg_zero (p : State 4 → ℝ) (h : ∑ j, p j = 1) (k : State 2) :
    ∑ j, p j * (obs j - avg p) k = 0 := by
  simp only [PiLp.sub_apply,mul_sub,sum_sub_distrib,← sum_mul,h,one_mul]
  fin_cases k <;> norm_num [Fin.sum_univ_four,obs,avg]

theorem avg_bound {p : Table b} (hp : Rows p) (i : Fin b.N) (j : State 4) (k : State 2) :
    |(obs j - avg (p i)) k| ≤ 2 := by
  have h := hp.total i
  rw [Fin.sum_univ_four] at h
  have h₀ := hp.nonneg i 0
  have h₁ := hp.nonneg i 1
  have h₂ := hp.nonneg i 2
  have h₃ := hp.nonneg i 3
  have ho : |obs j k| ≤ 1 := by fin_cases k <;> fin_cases j <;> norm_num [obs]
  have ha : |avg (p i) k| ≤ 1 := by
    fin_cases k <;> simp [avg,abs_le] <;> constructor <;> linarith
  rw [PiLp.sub_apply]
  exact (abs_sub _ _).trans (by linarith)

theorem noise_second {p : Table b} (hp : Rows p) (s : Finset (Fin b.N)) :
    ∑ y, joint p y * ‖noise p s y‖^2 ≤ 8 * s.card / b.N := by
  have hk (k : State 2) :
      ∑ y, joint p y * ((noise p s y) k)^2 ≤ s.card * (2:ℝ)^2 / b.N := by
    simp only [noise,PiLp.smul_apply,smul_eq_mul,vsum_apply]
    exact hp.scaled p s (fun i j => (obs j - avg (p i)) k)
      (fun i => avg_zero _ (hp.total i) k) (fun i j => avg_bound hp i j k)
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_two,
    mul_add,sum_add_distrib]
  exact (add_le_add (hk 0) (hk 1)).trans_eq (by ring)

theorem noise_mix (p : Table b) (s : Finset (Fin b.N)) (x y : Pop 4 b) :
    noise p univ (mix s x y) = noise p sᶜ x + noise p s y := by
  rw [noise,← sum_compl_add_sum s,smul_add]
  congr 1
  · apply congrArg (b.t • ·)
    exact sum_congr rfl fun i hi => by simp [mix,mem_compl.mp hi]
  · apply congrArg (b.t • ·)
    exact sum_congr rfl fun i hi => by simp [mix,hi]

end LogArm
end Whittle
