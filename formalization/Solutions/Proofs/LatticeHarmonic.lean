/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LatticeCoordinates
public import Solutions.Proofs.FinitePhases
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Orthogonality of the characters of a rectangular count lattice -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
open Whittle.Fourier
variable {k : ℕ} {t : ℝ}

def harmonic (s z : V k) : ℂ := phase ((2*Real.pi) • s) z

theorem harmonic_eq (s z : V k) :
    harmonic s z = Complex.exp ((2*Real.pi*dot s z : ℝ) * Complex.I) := by
  rw [harmonic,phase,dot_comm,dot_smul,dot_comm]

theorem harmonic_norm (s z : V k) : ‖harmonic s z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem harmonic_cont (z : V k) : Continuous (fun s => harmonic s z) := by
  simp_rw [harmonic_eq,dot_comm _ z]
  have := dot_continuous z
  fun_prop

def interval (t : ℝ) : Set ℝ := Set.Icc (-(1/(2*t))) (1/(2*t))
def box (t : ℝ) : Set (V k) := WithLp.ofLp ⁻¹' (Set.univ.pi fun _ => interval t)

theorem mem_box {s : V k} : s ∈ box t ↔ ∀ i, |s i| ≤ 1/(2*t) := by
  simp only [box,Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,interval,Set.mem_Icc,abs_le]

theorem measurable_box (k : ℕ) (t : ℝ) : MeasurableSet (box (k := k) t) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage
    (PiLp.continuous_ofLp 2 _).measurable

theorem box_integral {f : V k → ℂ} (hf : Continuous f) :
    (∫ s in box t, f s) =
      ∫ s : State k → ℝ, f (WithLp.toLp 2 s)
        ∂Measure.pi (fun _ => volume.restrict (interval t)) := by
  have h := (PiLp.volume_preserving_toLp (State k)).restrict_preimage (measurable_box k t)
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ s : State k → ℝ, f (WithLp.toLp 2 s) ∂(Measure.pi (fun _ => volume)).restrict
    (Set.univ.pi fun _ => interval t)) = _
  rw [Measure.restrict_pi_pi]

theorem box_finite (k : ℕ) (t : ℝ) : IsFiniteMeasure (volume.restrict (box (k := k) t)) := by
  have h := (PiLp.volume_preserving_toLp (State k)).restrict_preimage (measurable_box k t)
  rw [← h.map_eq]
  have hi : IsFiniteMeasure ((Measure.pi (fun _ : State k => (volume : Measure ℝ))).restrict
      (Set.univ.pi fun _ => interval t)) := by
    rw [Measure.restrict_pi_pi]
    unfold interval
    infer_instance
  exact @Measure.isFiniteMeasure_map _ _ _ _ _ hi _

def wave (t : ℝ) (n : ℤ) (s : ℝ) : ℂ :=
  Complex.exp (((n:ℂ)*(2*Real.pi*Complex.I)*t)*s)

theorem wave_integral (ht : 0 < t) (n : ℤ) :
    (∫ s in interval t, wave t n s) = if n = 0 then (t:ℂ)⁻¹ else 0 := by
  have hu : 0 < 1/(2*t) := by positivity
  rw [interval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hu.le)]
  by_cases hn : n = 0
  · subst n
    simp [wave,intervalIntegral.integral_const,Complex.real_smul]
    ring
  have hp : (n:ℂ)*(2*Real.pi*Complex.I)*t ≠ 0 := by
    have hπ := Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hn)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hπ)) Complex.I_ne_zero))
      (by exact_mod_cast ht.ne')
  rw [ite_eq_right hn]
  unfold wave
  rw [integral_exp_mul_complex hp]
  rw [div_eq_zero_iff]
  left
  apply sub_eq_zero.mpr
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n,?_⟩
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  ring

end Support.Lattice
end Whittle
