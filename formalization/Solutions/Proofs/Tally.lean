/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CenteredMoments
public import Solutions.Proofs.AELimit

/-! # A pathwise strong law for bounded conditional differences -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Trajectory
variable {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {D : Dynamics S A} {π : Feedback S A} {ι : PMF S} {ρ : Measure (Paths S A)}

def tally (L : S → A → S → ℝ) : Test S A
  | [], _ => 0
  | z :: l, i => tally L l z.1 + L z.1 z.2 i

def moment (ρ : Measure (Paths S A)) (L : S → A → S → ℝ) (k n : ℕ) :=
  eval ρ n (fun l i => (tally L l i)^k)

omit [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
theorem eval_mul (ρ : Measure (Paths S A)) (n : ℕ) (c : ℝ) (g : Test S A) :
    eval ρ n (fun h i => c * g h i) = c * eval ρ n g :=
  integral_const_mul _ _

variable {L : S → A → S → ℝ} {B : ℝ}
namespace Follows
variable (H : Follows D π ι ρ) (hz : ∀ l i, D.cond i (π l i) (L i) = 0)
    (hb : ∀ i a j, (L i a j)^2 ≤ B)
include H hz hb

theorem moment_two (n : ℕ) : moment ρ L 2 n ≤ n * B := by
  have := H.prob
  induction n with
  | zero => simp [moment,H.initial,tally]
  | succ n ih =>
    rw [moment,H.step]
    have hh : eval ρ n (fun l i => (tally L l i)^2 + B) ≤ (↑(n+1:ℕ) : ℝ) * B := by
      rw [eval_add,H.const,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_left ih _
    apply le_trans _ hh
    apply H.mono n
    intro l i
    simp only [update,tally]
    exact D.cond_sq (hz l i) (hb i) (tally L l i)

theorem moment_four (hB : 0 ≤ B) (n : ℕ) :
    moment ρ L 4 n ≤ (4 * B^2) * n^2 := by
  have := H.prob
  induction n with
  | zero => simp [moment,H.initial,tally]
  | succ n ih =>
    rw [moment,H.step]
    have hh : eval ρ n (fun l i =>
        (tally L l i)^4 + 8 * B * (tally L l i)^2 + 3 * B^2) ≤
        (4 * B^2) * (↑(n+1:ℕ) : ℝ)^2 := by
      rw [eval_add,H.const,eval_add,eval_mul,Nat.cast_succ]
      have he := mul_le_mul_of_nonneg_left (H.moment_two hz hb n)
        (show 0 ≤ 8 * B by positivity)
      unfold moment at ih he
      linarith [sq_nonneg B]
    apply le_trans _ hh
    apply H.mono n
    intro l i
    simp only [update,tally]
    exact D.cond_fourth (hz l i) (hb i) (tally L l i)

omit hb in
theorem strong_law :
    ∀ᵐ ω ∂ρ, Tendsto (fun n : ℕ => tally L (hist n ω) (ω n).1 / n) atTop (𝓝 0) := by
  have := H.prob
  let r := fun p : S × A × S => L p.1 p.2.1 p.2.2
  have hB (i a j) : (L i a j)^2 ≤ ‖r‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm r (i,a,j)) _
  exact ae_fourth (S := fun n ω => tally L (hist n ω) (ω n).1)
    (fun n => eval_integrable ρ n (fun l i => (tally L l i)^4))
    (H.moment_four hz hB (sq_nonneg _))

end Follows
end Trajectory
end Whittle
