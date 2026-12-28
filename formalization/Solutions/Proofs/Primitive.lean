/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Powers

/-! # A primitive chain has one invariant law and scalar Poisson gains -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X] {Q : FinChain X}

namespace Positive
variable (H : Q.Positive)
include H

theorem constant {f : X → ℝ} (h : Q.T f = f) (x : X) : f = fun _ => f x := by
  obtain ⟨n,_,hp⟩ := H
  obtain ⟨i,_,hi⟩ := exists_max_image univ f ⟨x,mem_univ _⟩
  have he : ∀ j, f j = f i := by
    intro j
    apply (hi j (mem_univ j)).eq_of_not_lt
    intro hj
    have hlt : (Q.T^n) f i < f i := by
      rw [Q.powers_apply]
      refine lt_of_lt_of_eq ?_ (Q.powers_const n (f i) i)
      exact sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hi k hk) (hp i k).le)
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left hj (hp i j)⟩
    rw [Q.pow_fixed h] at hlt
    exact lt_irrefl _ hlt
  exact funext fun j => (he j).trans (he x).symm

theorem pos {p : X → ℝ} (h : Q.Balanced p) (i : X) : 0 < p i := by
  obtain ⟨n,_,hp⟩ := H
  have he (m : ℕ) (g : X → ℝ) : ∑ j, p j * (Q.T^m) g j = ∑ j, p j * g j := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_apply_eq_comp,h.2.2,ih]
  have hb : ∑ j, p j * (Q.mat^n) j i = p i := by
    simpa [powers_apply,mul_ite] using he n (fun j => if j = i then 1 else 0)
  obtain ⟨j,hj,hp'⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun j _ => h.1 j)).mp
    (by rw [h.2.1]; norm_num)
  rw [← hb]
  exact sum_pos' (fun j _ => mul_nonneg (h.1 j) (hp j i).le)
    ⟨j,hj,mul_pos hp' (hp j i)⟩

theorem poisson (r : X → ℝ) (x : X) : ∃ c : ℝ, ∃ h : X → ℝ,
    h x = 0 ∧ ∀ i, c + h i = r i + Q.T h i := by
  obtain ⟨g,u,hg,hu⟩ := Q.split r
  refine ⟨g x,u - (fun _ => u x), sub_self _,fun i => ?_⟩
  rw [H.constant hg x] at hu
  rw [hu, map_sub, Q.const]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end Positive

namespace Balanced
variable {p : X → ℝ} {c : ℝ} {r h : X → ℝ} (hp : Q.Balanced p)
include hp
omit [DecidableEq X] in
theorem residual (c : ℝ) (r h : X → ℝ) :
    ∑ i, p i * (c + h i - (r i + Q.T h i)) = c - ∑ i, p i * r i := by
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hp.2.2, ← sum_mul, hp.2.1]
  ring

omit [DecidableEq X] in
theorem gain (he : ∀ i, c + h i = r i + Q.T h i) : ∑ i, p i * r i = c := by
  have ht := hp.residual c r h
  simp only [he,sub_self,mul_zero,sum_const_zero] at ht
  exact (sub_eq_zero.mp ht.symm).symm

omit [DecidableEq X] in
theorem gain_le (he : ∀ i, r i + Q.T h i ≤ c + h i) : ∑ i, p i * r i ≤ c := by
  rw [← sub_nonneg, ← hp.residual c r h]
  exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sub_nonneg.mpr (he i))

theorem tight (H : Q.Positive) (hle : ∀ i, r i + Q.T h i ≤ c + h i)
    (he : ∑ i, p i * r i = c) (i : X) : c + h i = r i + Q.T h i := by
  have ht := hp.residual c r h
  rw [he,sub_self] at ht
  have h0 := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hp.1 j) (sub_nonneg.mpr (hle j)))).mp ht i (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (H.pos hp i).ne')

theorem unique (H : Q.Positive) {q : X → ℝ} (hq : Q.Balanced q) : p = q := by
  ext i
  obtain ⟨c,h,_,he⟩ := H.poisson (fun j => if j = i then 1 else 0) i
  simpa [mul_ite] using (hp.gain he).trans (hq.gain he).symm

end Balanced

theorem Positive.bias_unique (H : Q.Positive) {x : X} {r f g : X → ℝ} {c : ℝ}
    (hf : f x = 0) (hg : g x = 0)
    (he : ∀ i, c + f i = r i + Q.T f i) (he' : ∀ i, c + g i = r i + Q.T g i) : f = g := by
  have h : Q.T (f - g) = f - g := by
    ext i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    linarith [he i,he' i]
  apply sub_eq_zero.mp
  rw [H.constant h x, Pi.sub_apply, hf,hg,sub_self]
  rfl

end FinChain
end Whittle
