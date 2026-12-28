/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.History

/-! # Controlled trajectories with arbitrary finite-history kernels -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Trajectory
variable {S A : Type*} [Fintype S] [Fintype A]

abbrev Feedback (S A : Type*) := List (S × A) → S → PMF A
abbrev Paths (S A : Type*) := ℕ → S × A
abbrev Test (S A : Type*) := List (S × A) → S → ℝ

structure Dynamics (S A : Type*) [Fintype S] where
  P : S → A → S → ℝ
  pos : ∀ x a y, 0 ≤ P x a y
  total : ∀ x a, ∑ y, P x a y = 1

def join (p : S → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (u : S → PMF A) :
    PMF (S × A) :=
  lawOn univ (fun z => p z.1 * (u z.1 z.2).toReal)
    (fun _ => mul_nonneg (hp _) ENNReal.toReal_nonneg)
    (by rw [Fintype.sum_prod_type]; simp only [← mul_sum, pmf_total, mul_one, ht])
    (by simp)

variable [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]

theorem join_test (p : S → ℝ) (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (u : S → PMF A)
    (g : S × A → ℝ) :
    ∫ z, g z ∂(join p hp ht u).toMeasure =
      ∑ x, p x * ∑ a, (u x a).toReal * g (x,a) := by
  have hu : OnSet (join p hp ht u) univ := by intro x _; exact mem_univ _
  rw [hu.real, Fintype.sum_prod_type]
  simp only [join, lawOn_real, mul_sum, mul_assoc]

variable (D : Dynamics S A) (π : Feedback S A) (ι : PMF S)

def next (n : ℕ) : Kernel (Block (S × A) n) (S × A) where
  toFun v := (join (D.P (last v).1 (last v).2) (D.pos _ _) (D.total _ _) (π (full n v))).toMeasure
  measurable' := measurable_of_countable _

instance (n : ℕ) : IsMarkovKernel (next D π n) where
  isProbabilityMeasure v := by unfold next; simp only [Kernel.coe_mk]; infer_instance

abbrev start : PMF (S × A) :=
  join (fun x => (ι x).toReal) (fun _ => ENNReal.toReal_nonneg) (pmf_total ι) (π [])

abbrev process := law (start π ι).toMeasure (next D π)

def eval (ρ : Measure (Paths S A)) (n : ℕ) (g : Test S A) : ℝ :=
  ∫ ω, g (hist n ω) (ω n).1 ∂ρ

def update (g : Test S A) : Test S A := fun h x =>
  ∑ a, (π h x a).toReal * ∑ y, D.P x a y * g ((x,a) :: h) y

structure Follows (ρ : Measure (Paths S A)) : Prop where
  prob : IsProbabilityMeasure ρ
  initial : ∀ g, eval ρ 0 g = ∑ x, (ι x).toReal * g [] x
  step : ∀ n g, eval ρ (n+1) g = eval ρ n (update D π g)

theorem Follows.unique {D : Dynamics S A} {π : Feedback S A} {ι : PMF S}
    {ρ σ : Measure (Paths S A)} (h : Follows D π ι ρ) (k : Follows D π ι σ) : ρ = σ := by
  have := h.prob
  have := k.prob
  have he : ∀ n g, eval ρ n g = eval σ n g := by
    intro n
    induction n with
    | zero => intro g; rw [h.initial,k.initial]
    | succ n ih => intro g; rw [h.step,k.step,ih]
  exact hist_unique fun n f => he n (fun l _ => f l)

omit [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
theorem hist_zero (ω : Paths S A) : hist 0 ω = [] := by simp [hist]

theorem process_zero (f : List (S × A) → S × A → ℝ) :
    ∫ ω, f (hist 0 ω) (ω 0) ∂process D π ι =
      ∑ x, (ι x).toReal * ∑ a, (π [] x a).toReal * f [] (x,a) := by
  simp only [hist_zero]
  rw [integral_zero]
  exact join_test _ _ _ _ _

theorem process_step (n : ℕ) (f : List (S × A) → S × A → ℝ) :
    ∫ ω, f (hist (n+1) ω) (ω (n+1)) ∂process D π ι =
      ∫ ω, ∑ y, D.P (ω n).1 (ω n).2 y *
        ∑ a, (π (hist (n+1) ω) y a).toReal * f (hist (n+1) ω) (y,a) ∂process D π ι := by
  refine (integral_step (start π ι).toMeasure (next D π) n
    (fun p => f (full n p.1) p.2)).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => join_test _ _ _ _ _

theorem process_act (n : ℕ) (f : List (S × A) → S × A → ℝ) :
    ∫ ω, f (hist n ω) (ω n) ∂process D π ι =
      eval (process D π ι) n (fun h x => ∑ a, (π h x a).toReal * f h (x,a)) := by
  let g := fun (h : List (S × A)) (z : S × A) => ∑ a, (π h z.1 a).toReal * f h (z.1,a)
  change _ = ∫ ω, g (hist n ω) (ω n) ∂process D π ι
  cases n with
  | zero =>
    rw [process_zero, process_zero]
    simp only [g, pmf_const]
  | succ n =>
    rw [process_step, process_step D π ι n g]
    simp only [g, pmf_const]

theorem follows : Follows D π ι (process D π ι) where
  prob := by unfold process law; infer_instance
  initial g := by
    refine (process_zero D π ι (fun h z => g h z.1)).trans ?_
    simp only [pmf_const]
  step n g := by
    refine (process_step D π ι n (fun h z => g h z.1)).trans ?_
    simp only [pmf_const, hist_succ]
    exact process_act D π ι n (fun h z => ∑ y, D.P z.1 z.2 y * g (z :: h) y)

end Trajectory
end Whittle
