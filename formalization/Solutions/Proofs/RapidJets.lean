/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RapidDensity

/-! # Weighted bounds for a finite collection of derivatives and linear combinations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
open scoped ContDiff
namespace Support.Lattice
variable {k n : ℕ} {φ : V k → ℝ} {A B : ℝ}

theorem Rapid.jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V k → E} (hf : Rapid f) (m : ℕ) : Rapid (iteratedFDeriv ℝ m f) := by
  refine ⟨hf.smooth.iteratedFDeriv_right (by simp),fun n p => ?_⟩
  simp_rw [JetBounds.norm_iterated]
  exact hf.decay (n+m) p

theorem Rapid.left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V k → E} (hf : Rapid f)
    (L : E →L[ℝ] F) : Rapid (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.smooth,fun n p => ?_⟩
  obtain ⟨K,hK,hh⟩ := hf.decay n p
  refine ⟨‖L‖*K,by positivity,fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (L.norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (by simp)) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh x) (norm_nonneg _)

theorem Rapid.eval (h : Rapid φ) (w : Fin n → V k) :
    Rapid (fun z => iteratedFDeriv ℝ n φ z w) :=
  (h.jet n).left (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V k) ℝ w)

def order (k : ℕ) := (k+2)*(k+3)

structure Envelope (f : V k → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiff ℝ ∞ f
  bound : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n f x‖*(1+‖x‖)^order k ≤ A

theorem Rapid.envelope (h : Rapid φ) : ∃ A, Envelope φ A := by
  choose a ha hh using fun j : Fin 3 => h.decay j (order k)
  refine ⟨∑ j, a j, sum_nonneg fun j _ => ha j, h.smooth,fun n hn x => ?_⟩
  let j : Fin 3 := ⟨n,by omega⟩
  exact (hh j x).trans (single_le_sum (fun l _ => ha l) (mem_univ j))

namespace Envelope
variable {f g : V k → ℝ} {ι : Type*} [Fintype ι]

theorem weaken (hf : Envelope f A) (hab : A ≤ B) : Envelope f B :=
  ⟨hf.nonneg.trans hab,hf.smooth,fun j hj z => (hf.bound j hj z).trans hab⟩

theorem add (hf : Envelope f A) (hg : Envelope g B) :
    Envelope (fun z => f z + g z) (A+B) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.smooth.add hg.smooth,fun n hn x => ?_⟩
  change ‖iteratedFDeriv ℝ n (f+g) x‖ * _ ≤ _
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le (by simp)).contDiffAt
    (hg.smooth.of_le (by simp)).contDiffAt]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  exact add_le_add (hf.bound n hn x) (hg.bound n hn x)

theorem mul (hf : Envelope f A) {c : ℝ} (hc : |c| ≤ B) :
    Envelope (fun z => c*f z) (B*A) := by
  let L := c • (1 : ℝ →L[ℝ] ℝ)
  have hL : ‖L‖ ≤ B := by simpa [L,norm_smul] using hc
  refine ⟨mul_nonneg ((abs_nonneg _).trans hc) hf.nonneg,L.contDiff.comp hf.smooth,fun n hn x => ?_⟩
  change ‖iteratedFDeriv ℝ n (L ∘ f) x‖ * _ ≤ _
  refine (mul_le_mul_of_nonneg_right
    (L.norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (by simp)) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hL (hf.bound n hn x) (by positivity) ((abs_nonneg _).trans hc)

theorem sum {g : ι → V k → ℝ} {a : ι → ℝ} (hg : ∀ i, Envelope (g i) (a i)) :
    Envelope (fun z => ∑ i, g i z) (∑ i, a i) := by
  refine ⟨sum_nonneg fun i _ => (hg i).nonneg,ContDiff.sum fun i _ => (hg i).smooth,fun n hn x => ?_⟩
  rw [show (fun z => ∑ i, g i z) = ∑ i, g i by funext z; rw [Finset.sum_apply],
    iteratedFDeriv_sum_apply (fun i _ => ((hg i).smooth.of_le (by simp)).contDiffAt)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => (hg i).bound n hn x

theorem value (hf : Envelope f A) (x) : |f x| * (1+‖x‖)^order k ≤ A := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hf.bound 0 (by decide) x

end Envelope
end Support.Lattice
end Whittle
