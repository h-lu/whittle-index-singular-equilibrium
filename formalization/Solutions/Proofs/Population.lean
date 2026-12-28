/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Population
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Finite history expectations, conditional draws and Cesàro bounds (§2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset

variable {d : ℕ} {b : Budget}

namespace Budget
theorem N_pos (b : Budget) : 0 < b.N := b.pos.trans b.lt
theorem N_real (b : Budget) : 0 < (b.N : ℝ) := by exact_mod_cast b.N_pos
theorem sqrt_pos (b : Budget) : 0 < Real.sqrt b.N := Real.sqrt_pos.mpr b.N_real
theorem alpha_pos (b : Budget) : 0 < b.alpha :=
  div_pos (by exact_mod_cast b.pos) b.N_real
theorem alpha_lt (b : Budget) : b.alpha < 1 :=
  (div_lt_one b.N_real).mpr (by exact_mod_cast b.lt)
theorem t_pos (b : Budget) : 0 < b.t := inv_pos.mpr b.sqrt_pos
theorem alpha_eq (b : Budget) (q : ℝ) : b.alpha = q + b.t * b.beta q := by
  unfold alpha t beta
  have h := b.sqrt_pos
  have hn := b.N_real
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
end Budget

section
variable {ι : Type*} [Fintype ι]

theorem pmf_total (p : PMF ι) : ∑ i, (p i).toReal = 1 := by
  simpa only [tsum_fintype, ENNReal.toReal_one] using
    (ENNReal.tsum_toReal_eq p.apply_ne_top).symm.trans (congrArg ENNReal.toReal p.tsum_coe)

theorem pmf_const (p : PMF ι) (c : ℝ) : ∑ i, (p i).toReal * c = c := by
  rw [← sum_mul, pmf_total, one_mul]

theorem pmf_pure (i : ι) (f : ι → ℝ) : ∑ j, (PMF.pure i j).toReal * f j = f i := by
  classical
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [PMF.pure_apply, hj]
  · simp

theorem pmf_mono (p : PMF ι) {f g : ι → ℝ} (h : ∀ i ∈ p.support, f i ≤ g i) :
    ∑ i, (p i).toReal * f i ≤ ∑ i, (p i).toReal * g i := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h i hi) ENNReal.toReal_nonneg
  · simp [not_ne_iff.mp (mt (p.mem_support_iff i).mpr hi)]

theorem pmf_congr (p : PMF ι) {f g : ι → ℝ} (h : ∀ i ∈ p.support, f i = g i) :
    ∑ i, (p i).toReal * f i = ∑ i, (p i).toReal * g i :=
  le_antisymm (pmf_mono p fun i hi => (h i hi).le) (pmf_mono p fun i hi => (h i hi).ge)

theorem pmf_le (p : PMF ι) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ p.support, f i ≤ c) :
    ∑ i, (p i).toReal * f i ≤ c :=
  (pmf_mono p (g := fun _ => c) h).trans_eq (pmf_const p c)

theorem le_pmf (p : PMF ι) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ p.support, c ≤ f i) :
    c ≤ ∑ i, (p i).toReal * f i :=
  (pmf_const p c).symm.le.trans (pmf_mono p h)
end

namespace Arm

variable {D : Arm d} {π : Policy d b} {ι : Initial d b}
variable {g g' : Past d b → Pop d b → ℝ}

theorem Stochastic.nonneg (h : D.Stochastic) (a : Bool) (i k : State d) :
    0 ≤ D.P a i k := (h.2 i a).1 k

theorem Stochastic.total (h : D.Stochastic) (a : Bool) (i : State d) :
    ∑ j, D.P a i j = 1 := (h.2 i a).2

theorem step_total (h : D.Stochastic) (x : Pop d b) (a : Move b) :
    ∑ y, D.step x a y = 1 := by
  unfold step
  rw [← Fintype.prod_sum (fun l j => D.P (act a l) (x l) j)]
  simp [h.total]

theorem step_nonneg (h : D.Stochastic) (x : Pop d b) (a : Move b) (y : Pop d b) :
    0 ≤ D.step x a y := prod_nonneg fun _ _ => h.nonneg _ _ _

theorem step_const (h : D.Stochastic) (x : Pop d b) (a : Move b) (c : ℝ) :
    ∑ y, D.step x a y * c = c := by rw [← sum_mul, step_total h, one_mul]

theorem run_const (hD : D.Stochastic) (π : Policy d b) (c : ℝ) (n : ℕ) (h x) :
    D.run π (fun _ _ => c) n h x = c := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp_rw [run, ih, step_const hD, pmf_const]

theorem run_mono (hD : D.Stochastic) (π : Policy d b) (h : ∀ h x, g h x ≤ g' h x)
    (n : ℕ) (u x) : D.run π g n u x ≤ D.run π g' n u x := by
  induction n generalizing u x with
  | zero => exact h u x
  | succ n ih =>
    rw [run, run]
    exact pmf_mono _ fun a _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih _ _) (step_nonneg hD _ _ _)

theorem run_add_time (D : Arm d) (π : Policy d b) (g : Past d b → Pop d b → ℝ)
    (n m : ℕ) (h x) : D.run π g (n+m) h x = D.run π (D.run π g m) n h x := by
  induction n generalizing h x with
  | zero => rw [zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; simp only [run, ih]

theorem expect_succ (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (g : Past d b → Pop d b → ℝ) : D.expect π ι (n+1) g =
    D.expect π ι n (fun h x => ∑ a, (π h x a).toReal *
      ∑ y, D.step x a y * g ((x,a) :: h) y) := by
  unfold expect
  simp_rw [run_add_time]
  rfl

theorem expect_const (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (n : ℕ) (c : ℝ) : D.expect π ι n (fun _ _ => c) = c := by
  simp_rw [expect, run_const hD, pmf_const]

theorem expect_mono (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (n : ℕ) (h : ∀ h x, g h x ≤ g' h x) : D.expect π ι n g ≤ D.expect π ι n g' :=
  pmf_mono _ fun _ _ => run_mono hD π h n _ _

theorem run_sub (D : Arm d) (π : Policy d b) (n : ℕ) (h x) :
    D.run π (fun u y => g u y - g' u y) n h x =
      D.run π g n h x - D.run π g' n h x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [run, ih, mul_sub, sum_sub_distrib]

theorem expect_sub (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.expect π ι n (fun h x => g h x - g' h x) =
      D.expect π ι n g - D.expect π ι n g' := by
  simp only [expect, run_sub, mul_sub, sum_sub_distrib]

theorem run_sum (D : Arm d) (π : Policy d b) (n : ℕ) (h x)
    {I : Type*} (s : Finset I) (f : I → Past d b → Pop d b → ℝ) :
    D.run π (fun u y => ∑ i ∈ s, f i u y) n h x = ∑ i ∈ s, D.run π (f i) n h x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    simp only [run, ih]
    rw [sum_comm (s := s)]
    apply sum_congr rfl
    intro a _
    rw [← mul_sum, sum_comm (s := s)]
    simp only [mul_sum]

theorem expect_sum (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    {I : Type*} (s : Finset I) (f : I → Past d b → Pop d b → ℝ) :
    D.expect π ι n (fun h x => ∑ i ∈ s, f i h x) = ∑ i ∈ s, D.expect π ι n (f i) := by
  simp only [expect, run_sum, mul_sum]
  rw [sum_comm]

theorem run_mul (D : Arm d) (π : Policy d b) (n : ℕ) (h x) (c : ℝ) :
    D.run π (fun u y => g u y * c) n h x = D.run π g n h x * c := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [run, ih, sum_mul, mul_assoc]

theorem expect_mul (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) (c : ℝ) :
    D.expect π ι n (fun h x => g h x * c) = D.expect π ι n g * c := by
  simp only [expect, run_mul, sum_mul, mul_assoc]

theorem reward_bound (D : Arm d) (b : Budget) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Pop d b, ∀ a, |D.reward x a| ≤ c := by
  use ∑ x : Pop d b, ∑ a, |D.reward x a|
  refine ⟨by positivity, fun x a => ?_⟩
  exact (single_le_sum (f := fun a => |D.reward x a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
    (single_le_sum (f := fun x => ∑ a, |D.reward x a|) (fun _ _ => by positivity) (mem_univ x))

theorem meanReward_bound (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    {c : ℝ} (hc : ∀ x : Pop d b, ∀ a, |D.reward x a| ≤ c) (n : ℕ) :
    |D.meanReward π ι n| ≤ c := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← expect_const hD π ι n (-c)]
    exact expect_mono hD π ι n fun _ x => le_pmf _ fun a _ => (abs_le.mp (hc x a)).1
  · rw [← expect_const hD π ι n c]
    exact expect_mono hD π ι n fun _ x => pmf_le _ fun a _ => (abs_le.mp (hc x a)).2

theorem cesaro_bound (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ x : Pop d b, ∀ a, |D.reward x a| ≤ c) (n : ℕ) :
    |D.cesaro π ι n| ≤ c := by
  rcases n with _ | n
  · simpa [cesaro]
  rw [cesaro, abs_div, Nat.abs_cast]
  refine (div_le_iff₀ (by positivity)).mpr ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum fun k _ => meanReward_bound hD π ι hc k).trans ?_
  simp [mul_comm]

theorem cesaro_bounded (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) :
    IsBoundedUnder (· ≤ ·) atTop (D.cesaro π ι) ∧
    IsBoundedUnder (· ≥ ·) atTop (D.cesaro π ι) := by
  obtain ⟨c, hc0, hc⟩ := D.reward_bound b
  exact ⟨isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (cesaro_bound hD π ι hc0 hc n)).2),
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (abs_le.mp (cesaro_bound hD π ι hc0 hc n)).1)⟩

theorem lower_le_upper (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) :
    D.lower π ι ≤ D.upper π ι :=
  liminf_le_limsup (cesaro_bounded hD π ι).1 (cesaro_bounded hD π ι).2

theorem upper_le_hard (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) :
    D.upper π ι ≤ D.hard b ι := by
  refine le_ciSup (f := fun p => D.upper p ι) ?_ π
  obtain ⟨c, hc0, hc⟩ := D.reward_bound b
  refine ⟨c, ?_⟩
  rintro _ ⟨π', rfl⟩
  exact limsup_le_of_le (cesaro_bounded hD π' ι).2.isCoboundedUnder_le
    (Eventually.of_forall fun n => (abs_le.mp (cesaro_bound hD π' ι hc0 hc n)).2)

theorem upper_mono (hD : D.Stochastic) {π π' : Policy d b} {ι : Initial d b}
    (h : ∀ n, D.meanReward π ι n ≤ D.meanReward π' ι n) :
    D.upper π ι ≤ D.upper π' ι :=
  limsup_le_limsup (Eventually.of_forall fun _ =>
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity))
    (cesaro_bounded hD π ι).2.isCoboundedUnder_le (cesaro_bounded hD π' ι).1

theorem hard_eq_of_max (π : Policy d b) (ι : Initial d b)
    (h : ∀ π', D.upper π' ι ≤ D.upper π ι) : D.hard b ι = D.upper π ι := by
  let : Nonempty (Policy d b) := ⟨π⟩
  exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt h (fun _ hw => ⟨π, hw⟩)

theorem upper_of_limit {v : ℝ} (h : Tendsto (D.meanReward π ι) atTop (𝓝 v)) :
    D.upper π ι = v := by
  apply Tendsto.limsup_eq
  unfold cesaro
  simpa [div_eq_inv_mul] using h.cesaro

end Arm
end Whittle
