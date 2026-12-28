/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Primitive
public import Solutions.Proofs.Recurrence
public import Solutions.Proofs.Vectors

/-! # Stationary gains, normalized biases and a change of one row -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support

namespace Arm
variable {d : ℕ} {D : Arm d} {ν : ℝ} {f : Rule d} {z : ℝ × V d}

/-- Immediate reward less the activation price. -/
def net (D : Arm d) (ν : ℝ) (f : Rule d) (i : State d) : ℝ :=
  D.r (f i) i - ν * bit (f i)

theorem charged_single (hD : D.Stochastic) (ν : ℝ) (f : Rule d) (h : V d) (i : State d) :
    D.charged ν h i (f i) = D.net ν f i + (single hD f).T h.ofLp i := rfl

theorem invariant_iff (hD : D.Stochastic) (f : Rule d) (p : V d) :
    simplex p ∧ linear (D.transition f).transpose p = p ↔ (single hD f).Balanced p.ofLp := by
  rw [FinChain.balanced_iff]
  constructor
  · rintro ⟨⟨hp,ht⟩,he⟩
    refine ⟨hp,ht,fun i => ?_⟩
    exact (linear_transpose_apply _ p i).symm.trans (congrArg (fun x : V d => x i) he)
  · rintro ⟨hp,ht,he⟩
    exact ⟨⟨hp,ht⟩, PiLp.ext fun i => (linear_transpose_apply _ p i).trans (he i)⟩

theorem rule_law (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    ∃! p, simplex p ∧ linear (D.transition f).transpose p = p := by
  let : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  obtain ⟨p,hp⟩ := (single hD f).stationary
  refine ⟨vec p,(invariant_iff hD f _).mpr hp,fun y hy => ?_⟩
  exact congrArg vec (((invariant_iff hD f y).mp hy).unique (hR.positive hD f) hp)

theorem rule_gain (hD : D.Stochastic) {p : State d → ℝ} (hp : (single hD f).Balanced p)
    (he : ruleEquation D ν f z) : ∑ i, p i * D.net ν f i = z.1 :=
  hp.gain (h := z.2.ofLp) he.2

theorem rule_pair (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) (f : Rule d) :
    ∃! z, ruleEquation D ν f z := by
  let x : State d := ⟨0,hD.1⟩
  let : Nonempty (State d) := ⟨x⟩
  have H := hR.positive hD f
  obtain ⟨g,h,hx,he⟩ := H.poisson (D.net ν f) x
  have hh : ruleEquation D ν f (g,vec h) :=
    ⟨fun i hi => (congrArg h (show i = x from Fin.ext hi)).trans hx,he⟩
  refine ⟨(g,vec h),hh,fun z hz => ?_⟩
  obtain ⟨p,hp⟩ := (single hD f).stationary
  have hg : z.1 = g := (rule_gain hD hp hz).symm.trans (rule_gain hD hp hh)
  refine Prod.ext hg (congrArg vec (H.bias_unique (f := z.2.ofLp) (g := h)
    (hz.1 x rfl) hx (r := D.net ν f) (c := g) ?_ he))
  rw [← hg]
  exact hz.2

/-- The gain difference equals the new occupation average of the old residual. -/
theorem performance_difference (hD : D.Stochastic) {g : Rule d} {p : State d → ℝ}
    (hp : (single hD g).Balanced p) {z' : ℝ × V d} (he : ruleEquation D ν g z')
    (z : ℝ × V d) : z'.1 - z.1 =
      ∑ i, p i * (D.charged ν z.2 i (g i) - (z.1 + z.2 i)) := by
  have ht := hp.residual z.1 (D.net ν g) z.2.ofLp
  rw [rule_gain hD hp he] at ht
  rw [← neg_sub, ← ht, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_neg, neg_sub]; rfl

theorem row_switch (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) (i : State d)
    (hi : f i = false) (p : V d) (hs : simplex p)
    (hp : linear (D.transition (Function.update f i true)).transpose p = p)
    (z z' : ℝ × V d) (he : ruleEquation D ν f z)
    (he' : ruleEquation D ν (Function.update f i true) z') :
    0 < p i ∧ z'.1 - z.1 =
      p i * (D.charged ν z.2 i true - D.charged ν z.2 i false) := by
  have h := (invariant_iff hD _ _).mp ⟨hs,hp⟩
  refine ⟨(hR.positive hD _).pos h i,?_⟩
  rw [performance_difference hD h he' z, sum_eq_single i]
  · rw [Function.update_self, he.2, hi]
  · intro j _ hj
    rw [Function.update_of_ne hj, he.2,sub_self,mul_zero]
  · simp

end Arm

theorem Proofs.rowChange : RowChangeGoal := by
  intro d D hD hR ν f
  exact ⟨Arm.rule_law hD hR f,Arm.rule_pair hD hR ν f,
    fun i hi => fun p hs hp z z' he he' => Arm.row_switch hD hR f i hi p hs hp z z' he he'⟩

end Whittle
