/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Reset
public import Whittle.Gaussian

/-! # Prices, strictness, relaxation and covariance of the reset example -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Reset

theorem stochastic : arm.Stochastic := by
  refine ⟨by decide, fun i a => ⟨fun k => ?_, ?_⟩⟩
  · change (0:ℝ) ≤ 1/2
    norm_num
  · norm_num [mass, Fin.sum_univ_two, Arm.row, arm, vec]

theorem recurrent : arm.Recurrent := by
  intro f
  refine ⟨1, by decide, fun i k => ?_⟩
  rw [pow_one]
  change (0:ℝ) < 1/2
  norm_num

def prices : V 2 := vec ![1, 0]

theorem active_charge (ν : ℝ) (h : V 2) (i : State 2) :
    arm.charged ν h i true = arm.charged ν h i false + (prices i - ν) := by
  simp [Arm.charged, Arm.row, arm, bit, prices, vec]
  ring

theorem has_pair (ν : ℝ) : ∃ z, arm.Bellman ν z := by
  let w : V 2 := vec fun i => max 0 (prices i - ν)
  let h : V 2 := vec fun i => w i - w 0
  refine ⟨(arm.charged ν h 0 false + w 0, h), ?_, ?_⟩
  · intro i hi
    have : i = 0 := Fin.ext hi
    simp [this, h, vec]
  · intro i
    change arm.charged ν h 0 false + w 0 + (w i - w 0) = _
    have he : arm.charged ν h i false = arm.charged ν h 0 false := rfl
    change _ = max (arm.charged ν h i false) (arm.charged ν h i true)
    rw [active_charge, he]
    rw [show arm.charged ν h 0 false + w 0 + (w i - w 0) =
        arm.charged ν h 0 false + w i by ring]
    change _ + max 0 (prices i - ν) = _
    rw [add_max, add_zero]

theorem passive_iff (ν : ℝ) (i : State 2) :
    arm.optimalAction ν i false ↔ prices i ≤ ν := by
  constructor
  · rintro ⟨z,hz,he⟩
    rw [hz.2, active_charge] at he
    linarith [le_max_right (arm.charged ν z.2 i false)
      (arm.charged ν z.2 i false + (prices i - ν))]
  · intro h
    obtain ⟨z,hz⟩ := has_pair ν
    refine ⟨z, hz, ?_⟩
    rw [hz.2, active_charge, max_eq_left (by linarith)]

theorem indices : arm.index = ![1, 0] := by
  funext i
  change sInf {ν | arm.optimalAction ν i false} = prices i
  simp_rw [passive_iff]
  exact csInf_Ici

theorem standard : arm.Standard := by
  refine ⟨stochastic, recurrent, ?_, ?_⟩
  · intro ν ν' h i
    rw [passive_iff, passive_iff]
    exact fun hi => hi.trans h.le
  · rw [indices]
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at *

theorem strict : cut.Strict arm (1/2) := by
  constructor
  · rw [indices]; norm_num [cut]
  · intro i
    have hz : arm.Bellman (1/2) (arm.gh (1/2)) := Classical.epsilon_spec (has_pair _)
    change 0 < arm.slack (1/2) i (!cut.high i)
    rw [Arm.slack, hz.2, active_charge]
    fin_cases i
    · change 0 < max _ (_ + ((1:ℝ) - 1/2)) - arm.charged _ _ 0 false
      rw [max_eq_right (by linarith)]
      linarith!
    · change 0 < max _ (_ + ((0:ℝ) - 1/2)) - arm.charged _ _ 1 true
      rw [active_charge, max_eq_left (by linarith)]
      change 0 < _ - (_ + ((0:ℝ) - 1/2))
      linarith!

theorem support : simplex cut.p := by
  constructor
  · intro i
    fin_cases i <;> norm_num [cut, vec]
  · norm_num [mass, cut, vec, Fin.sum_univ_two]

theorem fluid_eq (q : ℝ) {m : V 2} (hm : simplex m) : arm.fluid q m = cut.p := by
  have he : ∀ (i : State 2) a, arm.row i a = cut.p := by
    intro i a
    ext j
    fin_cases j <;> rfl
  simp_rw [Arm.fluid, he, ← add_smul, sub_add_cancel, ← Finset.sum_smul]
  rw [show ∑ i, m i = 1 from hm.2, one_smul]

theorem singular : cut.Singular arm := by
  refine ⟨⟨by norm_num [cut], by norm_num [cut], support, fluid_eq _ support⟩, rfl, ?_⟩
  have he : Finset.Iic (0 : Fin 2) = {0} := by decide
  change ∑ i ∈ Finset.Iic (0 : Fin 2), cut.p i = _
  rw [he, Finset.sum_singleton]
  rfl

theorem uniform : arm.Uniform cut.q cut.p := by
  intro ε hε
  refine ⟨1, fun n hn m hm => ?_⟩
  obtain _|n := n
  · omega
  rw [Function.iterate_succ_apply, fluid_eq _ hm,
    Function.iterate_fixed (fluid_eq cut.q support), sub_self, norm_zero]
  exact hε

theorem value : arm.relaxed cut.q = ratio 1 2 := by
  apply IsGreatest.csSup_eq
  constructor
  · let z : State 2 → Bool → ℝ := fun i a => if a then ![1/2, 0] i else ![0, 1/2] i
    refine ⟨z, ?_, ?_⟩
    · change arm.feasibleLP cut.q z
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i a
        fin_cases i <;> cases a <;> norm_num [z]
      · intro k
        fin_cases k <;> norm_num [z, arm, Fin.sum_univ_two, Fintype.sum_bool]
      · norm_num [z, Fin.sum_univ_two, Fintype.sum_bool]
      · norm_num [z, cut, Fin.sum_univ_two]
    · norm_num [Arm.payoffLP, z, arm, ratio, natReal, Fin.sum_univ_two, Fintype.sum_bool]
  · rintro _ ⟨z,hz,rfl⟩
    change arm.feasibleLP cut.q z at hz
    have h := hz.2.2.2
    norm_num [cut, Fin.sum_univ_two] at h
    norm_num [Arm.payoffLP, arm, ratio, natReal, Fin.sum_univ_two, Fintype.sum_bool]
    linarith [hz.1 1 true]

theorem rank : cut.Rank arm := by
  intro y hy
  have h0 : y 0 + y 1 = 0 := by
    have hm : y ∈ tangent 2 := hy.1
    simpa [tangent, LinearMap.mem_ker, Fin.sum_univ_two] using hm
  refine ⟨(2:ℝ) • y, ?_⟩
  have h : linear (cut.cov arm) ((2:ℝ) • y) = y := by
    ext i
    fin_cases i <;>
      norm_num [linear, Matrix.mulVec, dotProduct,
        Cut.cov, catCov, Arm.row, arm, vec, cut, Fin.sum_univ_two] <;> linarith
  rw [h]
  exact Submodule.starProjection_eq_self_iff.mpr hy

end Reset
end Whittle
