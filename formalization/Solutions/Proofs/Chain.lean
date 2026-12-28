/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Population

/-! # Finite Markov chains with several closed classes (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {X : Type*} [Fintype X]

/-- The transition acts on test functions, in particular on reward vectors.
No irreducibility condition enters the finite-population argument. -/
structure FinChain (X : Type*) [Fintype X] where
  P : X → X → ℝ
  nonneg : ∀ i j, 0 ≤ P i j
  total : ∀ i, ∑ j, P i j = 1

namespace FinChain
variable (Q : FinChain X)

def T : Module.End ℝ (X → ℝ) where
  toFun f i := ∑ j, Q.P i j * f j
  map_add' f g := by ext; simp [mul_add, sum_add_distrib]
  map_smul' r f := by ext; simp [mul_left_comm, mul_sum]

theorem apply (f : X → ℝ) (i : X) : Q.T f i = ∑ j, Q.P i j * f j := rfl

theorem const (c : ℝ) : Q.T (fun _ => c) = fun _ => c := by
  ext i
  rw [apply, ← sum_mul, total, one_mul]

theorem mono {f g : X → ℝ} (h : f ≤ g) : Q.T f ≤ Q.T g :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (Q.nonneg i j)

theorem norm_le (f : X → ℝ) : ‖Q.T f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h : ∀ j, -‖f‖ ≤ f j ∧ f j ≤ ‖f‖ :=
    fun j => abs_le.mp (by simpa using norm_le_pi_norm f j)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo := Q.mono (f := fun _ => -‖f‖) (g := f) (fun j => (h j).1)
    rw [const] at hlo
    exact hlo i
  · have hup := Q.mono (f := f) (g := fun _ => ‖f‖) (fun j => (h j).2)
    rw [const] at hup
    exact hup i

theorem pow_norm_le (n : ℕ) (f : X → ℝ) : ‖(Q.T ^ n) f‖ ≤ ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (Q.norm_le _).trans ih

theorem pow_mono {f g : X → ℝ} (h : f ≤ g) (n : ℕ) : (Q.T^n) f ≤ (Q.T^n) g := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact Q.mono ih

theorem pow_fixed {g : X → ℝ} (hg : Q.T g = g) (n : ℕ) : (Q.T^n) g = g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hg]

/-- An invariant vector which is a one-step difference must vanish,
by telescoping and power boundedness. -/
theorem fixed_difference {g h : X → ℝ} (hg : Q.T g = g) (he : h - Q.T h = g) : g = 0 := by
  have hn (n : ℕ) : (n:ℝ) • g = h - (Q.T^n) h := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := Q.pow_fixed hg n
      conv_lhs => rw [Nat.cast_succ, add_smul, one_smul, ih, ← hstep]
      rw [← he, map_sub, pow_succ, mul_apply_eq_comp]
      abel
  by_contra h0
  obtain ⟨n,hlt⟩ := exists_nat_gt ((‖h‖ + ‖h‖) / ‖g‖)
  have hle := (norm_sub_le h ((Q.T ^ n) h)).trans (add_le_add_right (Q.pow_norm_le n h) _)
  rw [← hn, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hle
  exact (not_lt.mpr hle) ((div_lt_iff₀ (norm_pos_iff.mpr h0)).mp hlt)

/-- A gain vector and a bias exist without a unichain assumption. -/
theorem split (r : X → ℝ) :
    ∃ g h : X → ℝ, Q.T g = g ∧ r = g + (h - Q.T h) := by
  let F : Module.End ℝ (X → ℝ) := 1 - Q.T
  have hd : Disjoint (LinearMap.range F) (LinearMap.ker F) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro g ⟨h,he⟩ hg
    rw [LinearMap.mem_ker] at hg
    change g - Q.T g = 0 at hg
    exact Q.fixed_difference (sub_eq_zero.mp hg).symm he
  have htop : LinearMap.range F ⊔ LinearMap.ker F = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range F) (LinearMap.ker F)
    rw [hd.eq_bot, F.finrank_range_add_finrank_ker] at h
    simpa using h
  obtain ⟨u,⟨h,rfl⟩,g,hg,he⟩ := Submodule.mem_sup.mp
    (show r ∈ LinearMap.range F ⊔ LinearMap.ker F by rw [htop]; trivial)
  rw [LinearMap.mem_ker] at hg
  change g - Q.T g = 0 at hg
  exact ⟨g,h,(sub_eq_zero.mp hg).symm, he.symm.trans (add_comm _ _)⟩

theorem split_biased (r : X → ℝ) :
    ∃ g h k : X → ℝ, Q.T g = g ∧ r = g + (h - Q.T h) ∧ h = k - Q.T k := by
  obtain ⟨g,h,hg,hr⟩ := Q.split r
  obtain ⟨c,k,hc,hk⟩ := Q.split h
  refine ⟨g, k - Q.T k, k, hg, ?_, rfl⟩
  rw [hr, hk, map_add, hc]
  abel

theorem sum_split {r g h : X → ℝ} (hg : Q.T g = g) (hr : r = g + (h - Q.T h))
    (x : X) (n : ℕ) :
    ∑ j ∈ range n, (Q.T^j) r x = n * g x + (h x - (Q.T^n) h x) := by
  have he (j : ℕ) : (Q.T^j) r x = g x + ((Q.T^j) h x - (Q.T^(j+1)) h x) := by
    rw [hr, map_add, Q.pow_fixed hg, map_sub, pow_succ, mul_apply_eq_comp]
    rfl
  simp_rw [he]
  rw [sum_add_distrib, sum_range_sub' (fun j => (Q.T^j) h x)]
  simp

def avg (r : X → ℝ) (x : X) (n : ℕ) : ℝ := (∑ j ∈ range n, (Q.T^j) r x) / n

theorem avg_limit {r g h : X → ℝ} (hg : Q.T g = g) (hr : r = g + (h - Q.T h)) (x : X) :
    Tendsto (Q.avg r x) atTop (𝓝 (g x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := ‖h‖ + ‖h‖)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [avg, Q.sum_split hg hr, add_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),
      add_sub_cancel_left, norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (norm_le_pi_norm _ _) ((norm_le_pi_norm _ _).trans (Q.pow_norm_le n h))))
    (Nat.cast_nonneg _)

theorem exists_limit (r : X → ℝ) (x : X) : ∃ a, Tendsto (Q.avg r x) atTop (𝓝 a) := by
  obtain ⟨g,h,hg,hr⟩ := Q.split r
  exact ⟨_, Q.avg_limit hg hr x⟩

end FinChain
end Whittle
