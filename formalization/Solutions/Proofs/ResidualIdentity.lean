/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Transfer
public import Solutions.Proofs.OneStep
public import Solutions.Proofs.SecondSampling

/-! # Decomposition of the count Bellman discrepancy into two actions and two errors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch)

def firstGap (x u : V d) : ℝ :=
  dot (C.cost D ν) u + C.smooth D (C.bias D ν β i) (C.drift D x u) -
    (J C D ν β i + C.bias D ν β i x)

def secondGap (x u : V d) : ℝ :=
  secondObjective C D ν β i x u - secondBias C D ν β i x - S C D ν β i

theorem PN_combined (b : Budget) (m l : Counts d) :
    PN C D b m l (combined C D ν β b.t i) =
    PN C D b m l (C.bias D ν β i) + b.t * PN C D b m l (secondBias C D ν β i) := by
  simp only [PN,combined,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem discrepancy_errors (b : Budget) (m l : Counts d) :
    let β := b.beta C.q
    let h := C.bias D ν β i
    let W := secondBias C D ν β i
    let x := C.X b m
    let u := C.U b m l
    let y := C.drift D x u
    |discrepancyN C D ν i b m l - firstGap C D ν β i x u - b.t * secondGap C D ν β i x u| ≤
    |PN C D b m l h - C.smooth D h y - b.t * C.correction D h x u| +
      b.t * |PN C D b m l W - C.smooth D W y| := by
  dsimp only [discrepancyN]
  rw [PN_combined]
  unfold firstGap secondGap combined secondObjective
  conv_rhs => rhs; lhs; rw [← abs_of_pos b.t_pos]
  rw [← abs_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  ring

variable {C D ν β} {x : V d}

theorem BranchData.priority_gaps (H : BranchData C D ν .priority) (β : ℝ)
    (hx : x ∈ tangent d) :
    firstGap C D ν β .priority x (C.w β x) = 0 ∧
    secondGap C D ν β .priority x (C.w β x) = 0 := by
  constructor
  · have he := H.poisson_step β hx
    have hp := (H.smooth_info β _ (C.f_mem H.1.1 β hx)).2.1
    change C.projectedSmooth D (C.hW D ν β) _ = _ at hp
    rw [hp] at he
    change C.wCost D ν β x + C.smooth D (C.hW D ν β) (C.f D β x) -
      (C.JW D ν β + C.hW D ν β x) = 0
    simp only [Cut.bias] at he
    linarith only [he]
  obtain ⟨u,hu,he⟩ := (H.second_least β hx).1
  change u = C.w β (C.proj D x) at hu
  rw [← C.w_proj D hx] at hu
  subst u
  rw [secondGap,he]
  ring

end Support
end Whittle
