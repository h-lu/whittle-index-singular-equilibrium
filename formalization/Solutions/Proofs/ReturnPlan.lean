/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CorrectQuota

/-! # The return allocation and its exact integer realization -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d} {p : V d}

def basePlan (C : Cut d) (p : V d) : V d :=
  let x := p-C.p
  vec fun i => (1-C.tau x)*C.H i*C.p i + C.q*C.residualMass x i

theorem Singular.base_mass (h : C.Singular D) (hp : simplex p) :
    mass (C.basePlan p) = C.q := by
  have ht := residual_mass h (hp.tangent_sub h.1.simplex)
  simp only [basePlan,mass,vec_apply,sum_add_distrib,mul_assoc,← mul_sum]
  change (1-C.tau (p-C.p))*dot C.H C.p + C.q*mass (C.residualMass (p-C.p)) = _
  rw [ht,h.H]
  ring

theorem Singular.base_cap (h : C.Singular D) (hS : D.Standard) (hp : simplex p) (i) :
    0 ≤ C.basePlan p i ∧ C.basePlan p i ≤ p i := by
  let x := p-C.p
  have hm : C.tau x ≤ 1 := (h.tau_le hS).mpr fun j => by
    simpa [x] using hp.1 j
  have hi : 0 ≤ C.H i ∧ C.H i ≤ 1 := by cases he : C.high i <;> simp [Cut.H,he,bit]
  have hl := mul_nonneg (sub_nonneg.mpr hm) (h.1.simplex.1 i)
  have hb := h.residual_nonneg hS x i
  have he : p i = (1-C.tau x)*C.p i + C.residualMass x i := by
    simp only [residualMass,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,x,PiLp.sub_apply]
    ring
  change 0 ≤ (1-C.tau x)*C.H i*C.p i + C.q*C.residualMass x i ∧
    (1-C.tau x)*C.H i*C.p i + C.q*C.residualMass x i ≤ p i
  rw [mul_right_comm]
  exact ⟨add_nonneg (mul_nonneg hl hi.1) (mul_nonneg h.1.1.le hb),
    (add_le_add (mul_le_of_le_one_right hl hi.2) (mul_le_of_le_one_left hb h.1.2.1.le)).trans_eq he.symm⟩

def adjustedPlan (C : Cut d) (b : Budget) (m : Counts d) :=
  Arm.corrected (proportions b m) (C.basePlan (proportions b m)) C.q b.alpha

theorem return_eq_adjusted (C : Cut d) (b : Budget) (m : Counts d) (i) :
    C.returnPlan b m i = b.N*C.adjustedPlan b m i := rfl

theorem Singular.adjusted (h : C.Singular D) (hS : D.Standard) (hm : ValidCounts b m) :
    mass (C.adjustedPlan b m) = b.alpha ∧ ∀ i, 0 ≤ C.adjustedPlan b m i ∧
      C.adjustedPlan b m i ≤ proportions b m i ∧
      |C.adjustedPlan b m i - C.basePlan (proportions b m) i| ≤ |b.alpha-C.q| :=
  Arm.correction hm.simplex (h.base_cap hS hm.simplex) (h.base_mass hm.simplex)
    b.alpha_pos.le b.alpha_lt.le

theorem Singular.return_nonneg (h : C.Singular D) (hS : D.Standard) (hm : ValidCounts b m) (i) :
    0 ≤ C.returnPlan b m i :=
  mul_nonneg b.N_real.le ((h.adjusted hS hm).2 i).1

theorem Singular.far_exists (h : C.Singular D) (hS : D.Standard) (hm : ValidCounts b m) :
    ∃ l, FarRound C b m l := by
  obtain ⟨ha,hb⟩ := h.adjusted hS hm
  have he : dot (vec (fun _ : State d => (1:ℝ))) (C.returnPlan b m) = (b.K : ℝ) := by
    simp only [dot,vec_apply,one_mul,return_eq_adjusted,← mul_sum]
    change (b.N:ℝ)*mass (C.adjustedPlan b m) = _
    rw [ha,Budget.alpha,mul_div_cancel₀ _ b.N_real.ne']
  obtain ⟨l,hl⟩ := rounding.exists_counts (h.return_nonneg hS hm)
    (fun i => by simp) he ⟨b.K,by simp⟩
  refine ⟨l,⟨hm,fun i => hl.capacity ?_,?_⟩,hl⟩
  · rw [return_eq_adjusted,← le_div_iff₀' b.N_real]
    exact (hb i).2.1
  · have ht := hl.1
    simp only [dot,vec_apply,one_mul,← Nat.cast_sum,Nat.cast_inj] at ht
    exact ht

theorem Singular.base_change (h : C.Singular D) (p : V d) (i) :
    C.returnChanges (p-C.p) i =
      if C.high i then p i-C.basePlan p i else C.basePlan p i := by
  cases hi : C.high i
  · simp [basePlan,returnChanges,Cut.H,hi,bit,abs_of_pos h.1.1]
  · simp only [basePlan,returnChanges,Cut.H,vec_apply,hi,bit,↓reduceIte,
      abs_of_neg (sub_neg.mpr h.1.2.1),residualMass,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,smul_eq_mul]
    ring

theorem returnChanges_scale (C : Cut d) (b : Budget) (m : Counts d) (i) :
    b.t * C.returnChanges (C.X b m) i = C.returnChanges (proportions b m-C.p) i := by
  rw [← C.t_X b m]
  simp only [returnChanges,vec_apply,residualMass,C.tau_smul b.t_pos.le,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

theorem Singular.far_gap (h : C.Singular D) (hf : Feasible b m l) (i) :
    b.t * |C.U b m l i-C.returnChanges (C.X b m) i| =
      |(l i : ℝ)/b.N - C.basePlan (proportions b m) i| := by
  rw [← abs_of_pos b.t_pos,← abs_mul,mul_sub,C.returnChanges_scale,
    h.base_change,U,vec_apply,← mul_assoc,← sq,b.t_sq,← div_eq_inv_mul]
  cases hi : C.high i
  · simp [hi,changes]
  · simp only [changes,hi,↓reduceIte,Nat.cast_sub (hf.2.1 i),sub_div]
    rw [proportions,vec_apply,sub_sub_sub_cancel_left,abs_sub_comm]

end Cut
end Whittle
