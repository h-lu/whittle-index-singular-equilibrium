/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinBounds
public import Solutions.Proofs.FiniteLaw

/-! # A common finitely supported probability for all tests of a bounded trial polynomial -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Polynomial
namespace Trials
variable {n : ℕ} {P : ℝ[X]} {f g : ℕ → ℝ}

def point (j : ℕ) (x : ℕ) : ℝ := if x = j then 1 else 0

theorem Bounded.congr (h : Bounded n P) (he : ∀ j ≤ n, f j = g j) :
    avg P f 0 = avg P g 0 := by
  have hh : avg P (fun x => f x - g x) 0 ∈ Set.Icc (0:ℝ) 0 := by
    apply h
    intro j hj
    simp [he j hj]
  rw [avg_sub] at hh
  exact sub_eq_zero.mp (le_antisymm hh.2 hh.1)

theorem Bounded.const (h : Bounded n P) (r : ℝ) : avg P (fun _ => r) 0 = r := by
  have hh : avg P (fun _ => r) 0 ∈ Set.Icc r r := by
    apply h
    exact fun _ _ => ⟨le_rfl,le_rfl⟩
  exact le_antisymm hh.2 hh.1

theorem avg_test_sum (P : ℝ[X]) {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (k : ℕ) :
    avg P (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, avg P (f i) k := by
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun x => (Finset.sum_apply (α := ℕ) (M := fun _ => ℝ) x s f).symm]
  simp only [avg,map_sum,Finset.sum_apply]

theorem avg_scale (P : ℝ[X]) (f : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    avg P (fun j => c * f j) k = c * avg P f k := by
  change avg P (c • f) k = _
  rw [avg,map_smul]
  rfl

theorem Bounded.point_bound (h : Bounded n P) (j : ℕ) : 0 ≤ avg P (point j) 0 := by
  have he : avg P (point j) 0 ∈ Set.Icc (0:ℝ) 1 := by
    apply h
    intro i _
    unfold point
    split <;> norm_num
  exact he.1

theorem Bounded.expand (h : Bounded n P) (f : ℕ → ℝ) :
    avg P f 0 = ∑ j ∈ range (n+1), avg P (point j) 0 * f j := by
  have he (x : ℕ) (hx : x ≤ n) : f x = ∑ j ∈ range (n+1), f j * point j x := by
    simp [point,mul_ite,mem_range.mpr (Nat.lt_succ_of_le hx)]
  rw [h.congr he,avg_test_sum (f := fun j i => f j * point j i)]
  simp_rw [avg_scale,mul_comm]

theorem Bounded.mono (h : Bounded n P) (he : ∀ j ≤ n, f j ≤ g j) :
    avg P f 0 ≤ avg P g 0 := by
  rw [h.expand f,h.expand g]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (he j (by simpa using hj))
    (h.point_bound _)

theorem Bounded.law (h : Bounded n P) :
    ∃ ρ : PMF ℕ, OnSet ρ (range (n+1)) ∧
      ∀ f : ℕ → ℝ, (∫ j, f j ∂ρ.toMeasure) = avg P f 0 := by
  let w := fun j => avg P (point j) 0
  have ht : ∑ j ∈ range (n+1), w j = 1 := by
    simpa only [h.const,mul_one,w] using (h.expand (fun _ => 1)).symm
  have hz (j) (hj : j ∉ range (n+1)) : w j = 0 := by
    refine (h.congr (g := fun _ => 0) ?_).trans (h.const 0)
    intro i hi
    simp [point,show i ≠ j by simp only [mem_range] at hj; omega]
  let ρ := lawOn (range (n+1)) w h.point_bound ht hz
  have he (j) : (ρ j).toReal = w j := lawOn_real ..
  have hs : OnSet ρ (range (n+1)) := by
    intro j hj
    by_contra hm
    exact (pmf_real_pos.mpr hj).ne' ((he j).trans (hz j hm))
  refine ⟨ρ,hs,fun f => ?_⟩
  rw [hs.real,h.expand]
  simp only [he,w]

end Trials
end Whittle
