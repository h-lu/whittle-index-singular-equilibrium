/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PhaseEdges

/-! # Reading frequencies and a uniform quadratic bound on the whole dual box -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice.Roots
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {t : ℝ} {s : V k}

def freq (R : Roots d k) : V k →L[ℝ] V d :=
  (2*Real.pi) • (ContinuousLinearMap.adjoint R.readMap)

theorem freq_dot (R : Roots d k) (s : V k) (x : V d) :
    dot (R.freq s) x = 2*Real.pi*dot s (R.coordinates x) := by
  rw [freq,smul_apply,dot_comm,dot_smul,dot_comm x,dot_inner,
    ContinuousLinearMap.adjoint_inner_left,dot_inner]
  rfl

theorem freq_char (R : Roots d k) (μ : Measure (V d)) (s : V k) :
    scaledCF (μ.map R.coordinates) s = charFun μ (R.freq s) := by
  have hm : Measurable R.coordinates := R.readMap.continuous.measurable
  rw [scaledCF,cf_map hm,cf]
  apply integral_congr_ae
  filter_upwards with x
  exact (harmonic_eq s (R.coordinates x)).trans (by rw [phase,R.freq_dot])

namespace Valid
variable (hR : R.Valid C D)
include hR

theorem read_vertex (j) : R.coordinates (e (R.vertex j)) = e j := by
  ext i
  simp [coordinates,e_apply,hR.2.2.1.eq_iff]

theorem read_root (j) : R.coordinates (e (R.root j)) = 0 := by
  ext i
  simp [coordinates,e_apply,hR.root_ne]

theorem phase_vertex (s : V k) (i : State k) :
    phase (R.freq s) (e (R.vertex i)) = Complex.exp ((2*Real.pi*s i:ℝ)*Complex.I) := by
  rw [phase,R.freq_dot,hR.read_vertex,dot_e]

theorem phase_root (s : V k) (j : State d) : phase (R.freq s) (e (R.root j)) = 1 := by
  rw [phase,R.freq_dot,hR.read_root,dot_inner,inner_zero_right,mul_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero]

theorem freq_read (s : V k) (j : State k) : R.freq s (R.vertex j) = 2*Real.pi*s j := by
  rw [← dot_e,R.freq_dot,hR.read_vertex,dot_e]

theorem deficit_bound (hS : D.Standard) (h : C.Singular D) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ box (k := k) 1,
      c * ‖s‖^2 ≤ deficit C D (R.freq s) := by
  choose a ha hb using fun i : State k => phase_edge hS h
    ((hR.2.1 (R.vertex i) (R.root (R.vertex i))).mp (hR.1 _).symm)
  have hn : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  refine ⟨(1+∑ i, a i)⁻¹,by positivity,?_⟩
  intro s hs
  rw [inv_mul_le_iff₀ (by positivity),add_mul,one_mul,sum_mul,EuclideanSpace.norm_sq_eq]
  refine le_add_of_nonneg_of_le (deficit_pos h hS.1 _) (sum_le_sum fun i _ => ?_)
  have he := hb i (R.freq s)
  rw [hR.phase_vertex,hR.phase_root] at he
  rw [Real.norm_eq_abs]
  have ht := mem_box.mp hs i
  rw [mul_one] at ht
  exact (pow_le_pow_left₀ (abs_nonneg _) (chord_lower ht) 2).trans he

theorem freq_lower (hS : D.Standard) (h : C.Singular D) :
    ∃ c : ℝ, 0 < c ∧ (∀ s : V k, c*‖s‖^2 ≤ quad (C.cov D) (R.freq s)) ∧
      ∀ t : ℝ, 0 < t → ∀ s ∈ box (k := k) t,
        t^2*(c*‖s‖^2) ≤ deficit C D (t • R.freq s) := by
  obtain ⟨c,hc,he⟩ := hR.deficit_bound hS h
  have step (t) (ht : 0 < t) (s : V k) (hs : s ∈ box t) :
      t^2*(c*‖s‖^2) ≤ deficit C D (t • R.freq s) := by
    have hm : t • s ∈ box 1 := by
      rw [mem_box]
      intro i
      rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,mul_one]
      have ht' := mem_box.mp hs i
      exact (mul_le_mul_of_nonneg_left ht' ht.le).trans_eq (by field_simp)
    have hh := he _ hm
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at hh
    exact le_trans (le_of_eq (by ring)) hh
  refine ⟨c,hc,fun s => ?_,step⟩
  let a := (2*(1+‖s‖))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hs : s ∈ box a := by
    apply mem_box.mpr
    intro i
    have he' : 1/(2*a) = 1+‖s‖ := by unfold a; field_simp
    rw [he']
    exact (abs_coord s i).trans (le_add_of_nonneg_left zero_le_one)
  have hp := (step a ha s hs).trans (deficit_le h hS.1 _)
  rw [quad_arg] at hp
  exact le_of_mul_le_mul_left hp (by positivity)

end Valid
end Support.Lattice.Roots
end Whittle
