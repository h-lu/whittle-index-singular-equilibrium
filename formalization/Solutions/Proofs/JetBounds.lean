/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondRegression

/-! # Uniform polynomial bounds on derivatives of smooth families -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
open scoped ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : ℝ} {k l : ℕ}

structure JetBounds (R : ℝ) (k : ℕ) (f : ℝ → E → F) : Prop where
  smooth : ∀ β, ContDiff ℝ ∞ (f β)
  bound : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x,
    ‖iteratedFDeriv ℝ n (f β) x‖ ≤ A * (1+‖x‖)^k

namespace JetBounds
variable {f g : ℝ → E → F} (H : JetBounds R k f)

theorem linear (R : ℝ) (L : E →L[ℝ] F) : JetBounds R 1 (fun _ => ⇑L) := by
  refine ⟨fun _ => L.contDiff,fun n => ⟨‖L‖,norm_nonneg _,fun β _ x => ?_⟩⟩
  rw [pow_one]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm _).trans (by gcongr; linarith)
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = (fun _ => L) from funext fun x =>
      L.hasFDerivAt.fderiv]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (by simp)
    | succ n => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

theorem sum {ι : Type*} [Fintype ι] {u : ι → ℝ → E → F} (h : ∀ i, JetBounds R k (u i)) :
    JetBounds R k (fun β x => ∑ i, u i β x) := by
  refine ⟨fun β => ContDiff.sum fun j _ => (h j).smooth β,fun n => ?_⟩
  choose a ha hb using fun j => (h j).bound n
  refine ⟨∑ j, a j,sum_nonneg fun j _ => ha j,fun β hβ x => ?_⟩
  rw [show (fun x => ∑ i, u i β x) = ∑ i, u i β by funext x; rw [Finset.sum_apply],
    iteratedFDeriv_sum_apply (fun j _ => (((h j).smooth β).of_le (by simp)).contDiffAt),sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hb j β hβ _)

include H

theorem add (H' : JetBounds R k g) : JetBounds R k (fun β x => f β x + g β x) := by
  refine ⟨fun β => (H.smooth β).add (H'.smooth β),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := H.bound n
  obtain ⟨B,hB,hb⟩ := H'.bound n
  refine ⟨A+B,by positivity,fun β hβ x => ?_⟩
  change ‖iteratedFDeriv ℝ n (f β + g β) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((H.smooth β).of_le (by simp)).contDiffAt
    ((H'.smooth β).of_le (by simp)).contDiffAt,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha _ hβ x) (hb _ hβ x))

theorem left (L : F →L[ℝ] G) : JetBounds R k (fun β x => L (f β x)) := by
  refine ⟨fun β => L.contDiff.comp (H.smooth β),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := H.bound n
  refine ⟨‖L‖*A,by positivity,fun β hβ x => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (H.smooth β).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (ha β hβ x) (norm_nonneg _))

theorem bilinear {g : ℝ → E → G} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (H' : JetBounds R l g) (B : F →L[ℝ] G →L[ℝ] T) :
    JetBounds R (k+l) (fun β x => B (f β x) (g β x)) := by
  refine ⟨fun β => (H.left B |>.smooth β).clm_apply (H'.smooth β),fun n => ?_⟩
  choose a ha hb using H.bound
  choose c hc hd using H'.bound
  refine ⟨‖B‖ * ∑ j ∈ range (n+1), (n.choose j:ℝ)*a j*c (n-j),
    mul_nonneg (norm_nonneg B) (sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (ha _)) (hc _)),fun β hβ x => ?_⟩
  rw [mul_assoc,sum_mul]
  refine (B.norm_iteratedFDeriv_le_of_bilinear (H.smooth β) (H'.smooth β) x (by simp)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (norm_nonneg B))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb j β hβ x) (Nat.cast_nonneg _))
    (hd (n-j) β hβ x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (ha _) (by positivity)))).trans_eq ?_
  rw [pow_add]
  ring

end JetBounds
end Whittle
