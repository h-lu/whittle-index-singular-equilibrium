/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LatticeHarmonic

/-! # Exact inversion at every translated node including those of zero mass -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
open Whittle.Fourier
variable {d k : ℕ} {t : ℝ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {R : Roots d k} {x y : V k}

def integerVec (n : State k → ℤ) : V k := vec fun i => n i

theorem wave_product (t : ℝ) (n : State k → ℤ) (s : State k → ℝ) :
    harmonic (WithLp.toLp 2 s) (t • integerVec n) = ∏ i, wave t (n i) (s i) := by
  rw [harmonic_eq,dot_smul]
  simp only [dot,integerVec,vec_apply,wave,Complex.ofReal_ofNat,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,← Complex.exp_sum,mul_sum,sum_mul]
  exact congrArg Complex.exp (sum_congr rfl fun i _ => by ring)

theorem harmonic_orthogonal (ht : 0 < t) (n : State k → ℤ) :
    (∫ s in box t, harmonic s (t • integerVec n)) =
      if t • integerVec n = 0 then (t:ℂ)⁻¹^k else 0 := by
  classical
  rw [box_integral (harmonic_cont _)]
  simp_rw [wave_product,integral_fintype_prod_eq_prod (fun i => wave t (n i)),wave_integral ht]
  split
  next h =>
    have hv := (smul_eq_zero.mp h).resolve_left ht.ne'
    have he (i) : n i = 0 := by
      have hh : (n i : ℝ) = 0 := congrArg (fun x : V k => x i) hv
      exact_mod_cast hh
    simp [he]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! hn
      apply h
      have hz : integerVec n = 0 := by ext i; simp [integerVec,hn]
      rw [hz,smul_zero]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem nodes_sub (hx : x ∈ R.nodes C D b m l) (hy : y ∈ R.nodes C D b m l) :
    ∃ n, x-y = b.t • integerVec n := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  refine ⟨p-q,?_⟩
  rw [add_sub_add_left_eq_sub,← smul_sub]
  congr 1
  ext i
  simp [integerVec]

def scaledCF (μ : Measure (V k)) (s : V k) := charFun μ ((2*Real.pi) • s)

theorem exact_inversion {μ : Measure (V k)} [IsFiniteMeasure μ]
    (hp : ∀ᵐ x ∂μ, x ∈ R.nodes C D b m l) (hy : y ∈ R.nodes C D b m l) :
    (μ.real {y} / b.t^k : ℝ) =
      (∫ s in box b.t, harmonic s (-y) * scaledCF μ s : ℂ) := by
  classical
  have := box_finite k b.t
  let F := fun s x : V k => harmonic s (x-y)
  have hf : Integrable (Function.uncurry F) ((volume.restrict (box b.t)).prod μ) := by
    have hc : Continuous (Function.uncurry F) := by
      simp only [F,harmonic_eq, dot_inner]
      fun_prop
    exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z => (harmonic_norm z.1 (z.2-y)).le)
  have he (s) : harmonic s (-y)*scaledCF μ s = ∫ x, F s x ∂μ := by
    rw [scaledCF,cf,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (mul_comm _ _).trans (phase_sub _ x y).symm)
  simp_rw [he]
  rw [integral_integral_swap hf]
  have hh : (∫ x, (∫ s in box b.t, F s x) ∂μ) =
      ∫ x, ({y} : Set (V k)).indicator (fun _ => (b.t:ℂ)⁻¹^k) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    obtain ⟨n,hn⟩ := nodes_sub hx hy
    simp only [F,hn,harmonic_orthogonal b.t_pos]
    simp only [← hn,sub_eq_zero]
    by_cases hh : x = y <;> simp [hh]
  rw [hh,integral_indicator_const _ (measurableSet_singleton _),Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_pow,div_eq_mul_inv,inv_pow]

end Support.Lattice
end Whittle
