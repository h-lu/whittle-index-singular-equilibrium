/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CutGeometry

/-! # Geometric decay of the threshold matrix on the zero-mass space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ} {x : V d}

def taxicab (x : V d) := ∑ i, |x i|

theorem taxicab_nonneg (x : V d) : 0 ≤ taxicab x := by
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem taxicab_bound (x : V d) : taxicab x ≤ d * ‖x‖ := by
  exact (sum_le_sum (s := univ) fun i _ => abs_coord x i).trans_eq (by simp [State])

namespace Cut
variable {C : Cut d} {D : Arm d}

theorem power_minor (C : Cut d) (hD : D.Stochastic) {k : ℕ} {u : ℝ}
    (hk : ∀ i j, u ≤ ((Arm.single hD C.high).mat ^ k) i j) (hx : x ∈ tangent d) :
    taxicab ((C.A D ^ k) x) ≤ (1 - d * u) * taxicab x := by
  let Q := Arm.single hD C.high
  have ht (i) : ∑ j, (Q.mat ^ k) i j = 1 := by simpa using Q.powers_const k 1 i
  have he (j) : (C.A D ^ k) x j = ∑ i, x i * ((Q.mat ^ k) i j - u) := by
    have h : ∑ i, x i = 0 := (mem_tangent x).mp hx
    rw [power_apply _ hD]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h,zero_mul,sub_zero,Q]
  simp only [taxicab,he]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans_eq ?_
  have h₁ (i j) : 0 ≤ (Q.mat ^ k) i j - u := sub_nonneg.mpr (hk i j)
  simp only [abs_mul,abs_of_nonneg (h₁ _ _)]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,sum_sub_distrib,ht,mul_comm]
  simp [State]

theorem minor_exists (C : Cut d) (hD : D.Stochastic) (hr : D.Recurrent) :
    ∃ k : ℕ, 0 < k ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ x ∈ tangent d, taxicab ((C.A D ^ k) x) ≤ θ * taxicab x := by
  let Q := Arm.single hD C.high
  obtain ⟨k,hk,hp⟩ := hr.positive hD C.high
  obtain ⟨⟨i,j⟩,_,hij⟩ := exists_min_image univ
    (fun p : State d × State d => (Q.mat ^ k) p.1 p.2) ⟨(C.j,C.j),mem_univ _⟩
  let u := min ((Q.mat^k) i j) (1/(2*d))
  have hd : (0:ℝ) < d := by exact_mod_cast hD.1
  have hu : 0 < u := lt_min (hp i j) (by positivity)
  have h : u * (2*d) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨k,hk,1 - d*u,by linarith,by linarith [mul_pos hd hu],fun _ hx => ?_⟩
  exact power_minor C hD (fun i' j' =>
    (min_le_left _ _).trans (hij (i',j') (mem_univ _))) hx

theorem power_l1 (C : Cut d) (hD : D.Stochastic) {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hc : ∀ x ∈ tangent d, taxicab ((C.A D ^ k) x) ≤ θ * taxicab x)
    (hx : x ∈ tangent d) (n : ℕ) :
    taxicab ((C.A D ^ n) x) ≤ θ^(n/k) * taxicab x := by
  have he (l : ℕ) : taxicab ((C.A D ^ (k*l)) x) ≤ θ^l * taxicab x := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ,add_comm,pow_add,mul_apply_eq_comp,pow_succ',mul_assoc]
      exact (hc _ (C.pow_mem hD hx _)).trans (mul_le_mul_of_nonneg_left ih hθ.le)
  conv_lhs => rw [← Nat.mod_add_div n k,pow_add,mul_apply_eq_comp]
  have h := power_minor C hD ((Arm.single hD C.high).powers_nonneg (n%k))
    (C.pow_mem hD hx (k*(n/k)))
  rw [mul_zero,sub_zero,one_mul] at h
  exact h.trans (he _)

theorem decay (C : Cut d) (hD : D.Stochastic) (hr : D.Recurrent) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧ r < 1 ∧ ∀ x ∈ tangent d, ∀ n : ℕ,
      ‖(C.A D ^ n) x‖ ≤ L * r^n * ‖x‖ := by
  obtain ⟨k,hk,θ,hθ,hθ',hc⟩ := C.minor_exists hD hr
  let r := θ ^ (1/(k:ℝ))
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hθ _
  have hr₁ : r < 1 := Real.rpow_lt_one hθ.le hθ' (by positivity)
  have he : r^k = θ := by
    unfold r
    rw [← Real.rpow_mul_natCast hθ.le,div_mul_cancel₀ _ (by positivity),Real.rpow_one]
  have hd : (0:ℝ) < d := by exact_mod_cast hD.1
  refine ⟨d/θ,r,by positivity,hr₀,hr₁,?_⟩
  intro x hx n
  have h : θ^(n/k) ≤ r^n / θ := by
    rw [le_div_iff₀ hθ,← pow_succ,← he,← pow_mul]
    exact pow_le_pow_of_le_one hr₀.le hr₁.le (Nat.lt_mul_div_succ n hk).le
  refine (norm_le_l1 _).trans ((C.power_l1 hD hθ hc hx n).trans ?_)
  exact (mul_le_mul h (taxicab_bound x) (taxicab_nonneg _) (by positivity)).trans_eq (by ring)

end Cut
end Whittle
