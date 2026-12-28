/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedPrices

/-! # The exact three change costs at the midpoint price -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Printed

def changeCost (t : Bool) : V 3 :=
  if t then vec ![58418501524650917069613/185542403217264550000000,38446513/100000000,
    234216850782440080950791/371084806434529100000000]
  else vec ![408929510672556419487291/1298797024499822200000000,38446513/100000000,
    409879533220673891425427/649398512249911100000000]

set_option maxHeartbeats 1200000 in
theorem cost_eq (t : Bool) : (cut t).cost (arm t) (middle t) = changeCost t := by
  obtain ⟨z,hz,_⟩ := Arm.rule_pair (stochastic t) (recurrent t) (middle t) (takeFirst 1)
  have ha := hz.2 0
  have hb := hz.2 1
  have hc := hz.2 2
  have hd := hz.1 0 rfl
  have he := (bellman (middle_zone t) hz).gh_eq (stochastic t) (recurrent t)
  ext i
  simp only [Cut.cost,vec_apply,Arm.slack,he,Cut.high,cut_j]
  clear hz he
  simp only [Arm.charged,dot,Fin.sum_univ_three,Arm.row_apply,entry] at ha hb hc ⊢
  cases t <;> norm_num [middle,takeFirst,prices,bit,active,passive,arm] at ha hb hc <;>
    fin_cases i <;> norm_num [middle,prices,arm,bit,active,passive,changeCost] <;> linarith

theorem strict (t : Bool) : (cut t).Strict (arm t) (middle t) := by
  constructor
  · rw [indices,cut_ell,cut_j]
    exact ⟨by unfold middle; linarith [(price_order t).2],
      by unfold middle; linarith [(price_order t).2]⟩
  · intro i
    rw [cost_eq]
    cases t <;> fin_cases i <;> norm_num [changeCost]

theorem cost_small (t : Bool) :
    (cut t).cost (arm t) (middle t) 0 ≤ 3845/10000 ∧
    (cut t).cost (arm t) (middle t) 1 ≤ 3845/10000 := by
  rw [cost_eq]
  cases t <;> norm_num [changeCost]

end Printed
end Whittle
