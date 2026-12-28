/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridError

/-! # Comparison of a cell difference with coordinate differences by Jensen's inequality -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice.Grid
variable {k : ℕ} {w : V k} {t r : ℝ} {p : V k → ℝ}

def step (t : ℝ) (i : State k) : V k := ((k:ℝ)*t) • e i

theorem step_int (t : ℝ) (i : State k) :
    step t i = t • integerVec (Pi.single i (k:ℤ)) := by
  ext j
  by_cases h : i = j
  · subst j
    simp [step,integerVec,e_apply,mul_comm]
  simp [step,integerVec,e_apply,h,Ne.symm h]

theorem step_norm (ht : 0 < t) (i : State k) : ‖step t i‖ = k*t := by
  rw [step,norm_smul,norm_e,mul_one,Real.norm_of_nonneg (by positivity)]

theorem gap_nonneg (hp : ConvexOn ℝ Set.univ p) (z v : V k) : 0 ≤ midGap p v z := by
  have hh := hp.2 (Set.mem_univ (z+v)) (Set.mem_univ (z-v))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • (z+v)+(1/2:ℝ) • (z-v) = z by module,smul_eq_mul,smul_eq_mul] at hh
  unfold midGap
  linarith

theorem gap_convex (hp : ConvexOn ℝ Set.univ p) (z : V k) :
    ConvexOn ℝ Set.univ (fun v => midGap p v z) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hi := hp.2 (Set.mem_univ (z+x)) (Set.mem_univ (z+y)) ha hb hab
  have hj := hp.2 (Set.mem_univ (z-x)) (Set.mem_univ (z-y)) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at hi
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul] at hj
  simp only [midGap,smul_eq_mul] at hi hj ⊢
  linarith only [hi,hj,congrArg (fun c => c * p z) hab]

theorem gap_scale (hp : ConvexOn ℝ Set.univ p) (z v : V k) (hr : |r| ≤ 1) :
    midGap p (r • v) z ≤ midGap p v z := by
  have hh := (gap_convex hp z).2 (Set.mem_univ v) (Set.mem_univ (-v))
    (show 0 ≤ (1+r)/2 by linarith [(abs_le.mp hr).1])
    (show 0 ≤ (1-r)/2 by linarith [(abs_le.mp hr).2]) (by ring)
  dsimp only at hh
  rw [show ((1+r)/2) • v+((1-r)/2) • (-v) = r • v by module,
    show midGap p (-v) z = midGap p v z by simp [midGap,sub_eq_add_neg,add_comm],
    ← add_smul,show (1+r)/2+(1-r)/2 = 1 by ring,one_smul] at hh
  exact hh

def coordGap (p : V k → ℝ) (t : ℝ) (z : V k) := ∑ i, midGap p (step t i) z

theorem gap_le (hp : ConvexOn ℝ Set.univ p) (hk : 0 < k) (ht : 0 < t)
    (hw : w ∈ cell 0 t) (z : V k) : midGap p w z ≤ coordGap p t z := by
  have hn : (1:ℝ) ≤ k := by exact_mod_cast hk
  let v := fun i => ((k:ℝ)*w i) • e i
  have hv : ∑ i, (k:ℝ)⁻¹ • v i = w := by
    simp only [v,smul_smul,inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)]
    exact coord_synthesis _
  have hh := (gap_convex hp z).map_sum_le (t := univ) (w := fun _ => (k:ℝ)⁻¹)
    (p := v) (fun _ _ => by positivity) (by simp [hk.ne']) (fun _ _ => Set.mem_univ _)
  rw [hv] at hh
  refine hh.trans (sum_le_sum fun i _ => ?_)
  rw [smul_eq_mul]
  refine (mul_le_of_le_one_left (gap_nonneg hp z _) (inv_le_one_of_one_le₀ hn)).trans ?_
  rw [show v i = (w i/t) • step t i by unfold v step; rw [smul_smul]; congr 1; field_simp]
  exact gap_scale hp z _ (by rw [abs_div,abs_of_pos ht,div_le_one ht]; exact cell_coord hw i)

end Support.Lattice.Grid
end Whittle
