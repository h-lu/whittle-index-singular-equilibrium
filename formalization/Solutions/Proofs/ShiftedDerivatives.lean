/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ShiftShape

/-! # Differentiating a translated rapidly decreasing test under the Lebesgue integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open scoped ContDiff
namespace Support.Lattice
open Grid
variable {k : ℕ} {φ g : V k → ℝ} {B : ℝ}

structure Test (g : V k → ℝ) (B : ℝ) : Prop where
  pos : 0 ≤ B
  cont : Continuous g
  bound : ∀ z, |g z| ≤ B*(1+‖z‖)

theorem TestShape.test {p : V k → ℝ} {K : ℝ} (hg : TestShape g p B K) : Test g B :=
  ⟨hg.nonneg,hg.cont,hg.bound⟩

namespace Test
variable (hg : Test g B) (hp : Rapid φ)
include hg hp

theorem local_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ H : V k → ℝ, Integrable H ∧ ∀ z w : V k, ‖w‖ ≤ R → ‖φ (z+w) * g z‖ ≤ H z := by
  obtain ⟨A,hA,ha⟩ := hp.decay 0 (k+2)
  refine ⟨_,(wt_int k).const_mul (A * (1+R)^(k+2) * B),fun z w hw => ?_⟩
  have he : ‖z-(z+w)‖ ≤ R := by simpa using hw
  have hh := pow_le_pow_left₀ (by positivity) (scale_le hR he) (k+2)
  rw [mul_pow,mul_comm] at hh
  have hh' : ‖φ (z+w)‖ * (1+‖z‖)^(k+2) ≤ A * (1+R)^(k+2) := by
    have hx := ha (z+w)
    rw [norm_iteratedFDeriv_zero] at hx
    refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  rw [norm_mul,Real.norm_eq_abs (g z),wt,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg.bound _) (norm_nonneg _))
    (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hh' hg.pos))
  rw [pow_succ (1+‖z‖) (k+1)]
  exact le_of_eq (by ring)

theorem shifted_int (w : V k) : Integrable (fun z => φ (z+w)*g z) := by
  obtain ⟨H,hi,h⟩ := hg.local_bound hp ‖w‖ (norm_nonneg _)
  have := hp.smooth.continuous
  have := hg.cont
  exact hi.mono' (by fun_prop) (ae_of_all _ fun z => h z _ le_rfl)

theorem int : Integrable (fun z => φ z*g z) := by
  simpa only [add_zero] using hg.shifted_int hp 0

theorem diagonal_int (n : ℕ) (w : V k) : Integrable (fun z => diagonal n φ z w * g z) :=
  hg.int (hp.eval (fun _ : Fin n => w))

theorem line_jet (v : V k) (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun t : ℝ => ∫ z, φ (z+t • v)*g z) s =
      ∫ z, diagonal n φ (z+s • v) v * g z := by
  let F := fun (j : ℕ) z => diagonal j φ z v
  have hr (j) : Rapid (F j) := hp.eval (fun _ : Fin j => v)
  have hi (j) (t : ℝ) := hg.shifted_int (hr j) (t • v)
  induction n generalizing s with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    obtain ⟨H,hH,hh⟩ := hg.local_bound (hr (n+1)) ((1+|s|)*‖v‖) (by positivity)
    have hb (z) (t : ℝ) (ht : t ∈ Metric.ball s 1) :
        ‖F (n+1) (z+t • v)*g z‖ ≤ H z := by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      apply hh
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_sub_abs_le_abs_sub t s]) (norm_nonneg _)
    have hd (z : V k) (t : ℝ) :
        HasDerivAt (fun r : ℝ => F n (z+r • v) * g z) (F (n+1) (z+t • v) * g z) t := by
      apply HasDerivAt.mul_const
      have hj := ((line_diff hp.smooth z v).differentiable_iteratedDeriv n (mod_cast ENat.natCast_lt_top n) t).hasDerivAt
      rw [← iteratedDeriv_succ] at hj
      simp_rw [funext (derivative_line hp.smooth z v n),derivative_line hp.smooth] at hj
      exact hj
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t z => F n (z+t • v)*g z) (F' := fun t z => F (n+1) (z+t • v)*g z)
      (Metric.ball_mem_nhds s one_pos) (Eventually.of_forall fun t => (hi n t).aestronglyMeasurable)
      (hi n s) (hi (n+1) s).aestronglyMeasurable (ae_of_all _ hb) hH
      (ae_of_all _ fun z t _ => hd z t)).2.deriv

end Test
end Support.Lattice
end Whittle
