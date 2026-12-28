/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PriorityGap

/-! # A common tangent-space test for the two first biases -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν R K A B : ℝ} {i : Branch}

structure Ambient (g p : V d → ℝ) (A B K : ℝ) : Prop where
  grow : 0 ≤ A
  coeff : 0 ≤ B
  lip : ValueLip p K
  convex : ConvexOn ℝ (tangent d : Set (V d)) p
  bound : ∀ x ∈ tangent d, |g x| ≤ A*(1+‖x‖)
  move : ∀ x ∈ tangent d, ∀ y ∈ tangent d, |g x-g y| ≤ A*(1+‖x‖+‖y‖)*‖x-y‖
  gap : ∀ x ∈ tangent d, ∀ v ∈ tangent d, |midGap g v x| ≤
    B*(1+‖x‖)*((1+‖v‖)*‖v‖^2 + midGap p v x)

theorem bias_ambient (H : BranchData C D ν i) (hR : 0 < R) :
    ∃ A B K : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ K ∧ ∀ β, |β| ≤ R →
      ∃ p, Ambient (C.bias D ν β i) p A B K := by
  cases i with
  | priority =>
    obtain ⟨A,_,hA,_,_,ha⟩ :=
      (Proofs.poisson _ _ _ H.1 H.2.1 H.2.2.2.1 H.2.2.1 ν H.2.2.2.2).2.2 R hR
    obtain ⟨B,hB,hb⟩ := H.priority_gap hR
    exact ⟨A,B,‖C.H‖,hA.le,hB,norm_nonneg _,fun β hβ =>
      ⟨C.kink β,hA.le,hB,C.kink_lip β,(C.kink_convex β).subset (Set.subset_univ _) (tangent d).convex,
        fun x hx => (ha β hβ x hx).2.1,fun x hx => (ha β hβ x hx).2.2,hb β hβ⟩⟩
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    refine ⟨_,1,_,T.k_nonneg,zero_le_one,T.k_nonneg,fun β _ => ?_⟩
    have h := (T.optimal H.2.1 H.1 H.2.2.2 β).normal
    refine ⟨C.v D ν β,T.k_nonneg,zero_le_one,h.lip,h.convex,?_,?_,?_⟩
    · exact fun x _ => (h.absolute x).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) T.k_nonneg)
    · intro x _ y _
      exact (h.lip.bound _ _).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        T.k_nonneg (by linarith [norm_nonneg x,norm_nonneg y])) (norm_nonneg _))
    intro x hx v hv
    have hg := midGap_nonneg h.convex hv hx
    rw [Cut.bias,abs_of_nonneg hg,one_mul]
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))

theorem Roots.write_tangent (S : Roots d k) (z : V k) : S.writeMap z ∈ tangent d := by
  rw [write_apply,lift]
  exact (tangent d).sum_mem fun j _ => (tangent d).smul_mem (z j)
    ((e_simplex _).tangent_sub (e_simplex _))

def shifted (S : Roots d k) (g : V d → ℝ) (a : V d) (z : V k) := g (a+S.writeMap z)

theorem shifted_cont {a : V d} (S : Roots d k) (ha : a ∈ tangent d)
    (H : BranchData C D ν i) (β : ℝ) : Continuous (shifted S (C.bias D ν β i) a) := by
  refine ((H.bias_profile.cont_fixed β).comp (show Continuous (fun z => a + S.writeMap z) by fun_prop)).congr
    (fun z => ?_)
  exact (H.bias_factor β _ ((tangent d).add_mem ha (S.write_tangent z))).symm

end Support.Lattice
end Whittle
