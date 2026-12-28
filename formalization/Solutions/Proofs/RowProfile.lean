/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowIteration

/-! # Linear rows with continuous coefficients and uniform growth in the projected state -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch}

theorem coord_synthesis (x : V d) : (∑ j, x j • e j) = x := by
  ext l
  rw [vsum_apply]
  simp [e_apply]

namespace Cut
structure Rows (C : Cut d) (D : Arm d) (k : ℕ) (f : ℝ → V d → V d → ℝ) : Prop where
  linear : ∀ β, ∀ y ∈ C.visible D, ∃ L : V d →ₗ[ℝ] ℝ, f β y = L
  profile : ∀ x, C.Profile D k (fun β y => f β y x)

namespace Rows
variable {f g : ℝ → V d → V d → ℝ} {y : V d} (H : C.Rows D k f)
include H

theorem expand (β : ℝ) (hy : y ∈ C.visible D) (x : V d) :
    f β y x = ∑ j, x j * f β y (e j) := by
  obtain ⟨L,hl⟩ := H.linear β _ hy
  have ht := congrArg L (coord_synthesis x)
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  rw [hl]
  exact ht.symm

theorem growth (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ y ∈ C.visible D, ∀ x,
      |f β y x| ≤ A*‖x‖*(1+‖y‖)^k := by
  choose a ha hb using fun j => (H.profile (e j)).growth R hR
  refine ⟨∑ j, a j,sum_nonneg (fun j _ => ha j),fun β hβ y hy x => ?_⟩
  rw [H.expand β hy,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_comm (a j),mul_assoc]
  exact mul_le_mul (abs_coord _ _) (hb j _ hβ _ hy) (abs_nonneg _) (norm_nonneg _)

theorem joint :
    Continuous (fun z : ℝ × V d × V d => f z.1 (C.proj D z.2.1) z.2.2) := by
  rw [show (fun z : ℝ × V d × V d => f z.1 (C.proj D z.2.1) z.2.2) =
      (fun z => ∑ j, z.2.2 j * f z.1 (C.proj D z.2.1) (e j)) from
        funext fun _ => H.expand _ (C.proj_mem D _) _]
  exact continuous_finsetSum _ fun j _ =>
    ((coord_continuous _).comp (continuous_snd.comp continuous_snd)).mul
      ((H.profile (e j)).cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

theorem add (G : C.Rows D k g) : C.Rows D k (fun β y x => f β y x + g β y x) := by
  refine ⟨?_,fun x => (H.profile x).add (G.profile x)⟩
  intro β y hy
  obtain ⟨L,hl⟩ := H.linear β _ hy
  obtain ⟨M,hm⟩ := G.linear β _ hy
  exact ⟨L+M,by rw [hl,hm]; rfl⟩

theorem comp (L : V d →ₗ[ℝ] V d) : C.Rows D k (fun β y x => f β y (L x)) := by
  refine ⟨?_,fun x => H.profile (L x)⟩
  intro β y hy
  obtain ⟨M,hm⟩ := H.linear β _ hy
  exact ⟨M.comp L,by rw [hm]; rfl⟩

theorem kernel (B : BranchData C D ν i) :
    C.Rows D k (fun β y x => C.Ykernel D ν β i (fun z => f β z x) y) := by
  refine ⟨?_,fun x => (H.profile x).kernel B⟩
  intro β y _
  have hi (x) := (H.profile x).next_int ν β i y
  have hl (z) := H.linear β _ (C.nextY_mem D ν β i y z)
  refine ⟨{ toFun := fun x => C.Ykernel D ν β i (fun z => f β z x) y
            map_add' := ?_
            map_smul' := ?_ },rfl⟩
  · intro x w
    rw [Ykernel,Ykernel,Ykernel,← integral_add (hi x) (hi w)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    obtain ⟨L,he⟩ := hl z
    dsimp only
    rw [he,map_add]
  · intro c x
    rw [Ykernel,Ykernel,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    obtain ⟨L,he⟩ := hl z
    dsimp only
    rw [he,map_smul,smul_eq_mul]

theorem iterate (B : BranchData C D ν i) (n : ℕ) :
    C.Rows D k (fun β y x => (C.Ykernel D ν β i)^[n] (fun z => f β z x) y) := by
  induction n with
  | zero => exact H
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.kernel B

end Rows
end Cut
end Whittle
