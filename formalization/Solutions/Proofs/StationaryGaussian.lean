/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Feller

/-! # The invariant law of the Gaussian recursion and positive mass on both sides -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {β R : ℝ} {μ : Measure (V d)}

theorem Singular.stationary_square (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (R : ℝ) :
    ∃ c M, 0 < c ∧ 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
      C.WInvariant D β (C.mu D β) ∧ SquareTail (C.mu D β) c M := by
  obtain ⟨c,M,hc,hM,ht⟩ := h.trans_square hS hu R
  refine ⟨c,M,hc,hM,?_⟩
  intro β hb
  let P := fun i => C.trans D β i 0
  have hp (n) : IsProbabilityMeasure (meanLaw P n) := meanLaw_prob (fun i => inferInstance) n
  have hs (n) : SquareTail (meanLaw P n) c M := meanLaw_square (ht β hb) n
  obtain ⟨φ,ν,hφ,hw⟩ := square_subseq hp hc hs
  have hi := h.mean_invariant hS.1 hφ hw
  have hg : C.WInvariant D β (C.mu D β) := Classical.epsilon_spec ⟨ν,hi⟩
  exact ⟨hg,(h.invariant_unique hS hu hi hg) ▸ hw.square hM.le (fun i => hs (φ i))⟩

theorem Singular.stationary (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (β : ℝ) : C.WInvariant D β (C.mu D β) := by
  obtain ⟨_,_,_,_,ht⟩ := h.stationary_square hS hu |β|
  exact (ht β le_rfl).1

theorem Singular.arrival_pos (h : C.Singular D) (hD : D.Stochastic)
    {n : ℕ} {x y : V d} (ha : C.arrivals D β n x y) {U : Set (V d)}
    (ho : IsOpen U) (hy : y ∈ U) :
    ∀ᶠ v in 𝓝 x, 0 < C.trans D β n v U := by
  induction n generalizing x with
  | zero =>
    have hx := (show x = y from ha).symm ▸ hy
    filter_upwards [ho.mem_nhds hx] with v hv
    rw [trans_zero,Measure.dirac_apply_of_mem hv]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨z,hz,ha⟩ := ha
    have hw : {p : V d × V d | 0 < C.trans D β n (C.f D β p.1 + p.2) U} ∈ 𝓝 (x,z) :=
      ((C.step_cont D β).tendsto (x,z)).eventually (ih ha)
    obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hw
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hB
    filter_upwards [hA] with v hv
    have hm : Measurable (fun t => C.trans D β n (C.f D β v + t) U) :=
      (C.trans_meas D β n ho.measurableSet).comp (measurable_const.add measurable_id)
    rw [trans_succ _ _ _ _ _ ho.measurableSet,lintegral_pos_iff_support hm]
    have hp : 0 < C.noise D (Metric.ball z r) := gaussian_ball (h.cov_psd hD) z hz r hr
    refine hp.trans_le (measure_mono ?_)
    intro t ht
    change C.trans D β n (C.f D β v+t) U ≠ 0
    have hh := @hsub (v,t) ⟨hv,hball ht⟩
    exact (show 0 < C.trans D β n (C.f D β v+t) U from hh).ne'

theorem Singular.side_pos (h : C.Singular D) (hS : D.Standard) (hi : C.WInvariant D β μ)
    (a : Bool) {U : Set (V d)} (ho : IsOpen U) (hh : ∀ x, C.side β 1 a x → x ∈ U) :
    0 < μ U := by
  have := hi.1
  obtain ⟨n,hn⟩ := h.delay hS
  have hp (x : V d) : 0 < C.trans D β (n+1) x U := by
    obtain ⟨y,hy,hs⟩ := prescribe hn β 1 [a] x
    exact (h.arrival_pos hS.1 hy ho (hh y hs.1)).self_of_nhds
  have he := C.evolve_iter D β μ (n+1) ho.measurableSet
  rw [Function.iterate_fixed (show evolveW C D β μ = μ from hi.2.2)] at he
  rw [he,lintegral_pos_iff_support (C.trans_meas D β _ ho.measurableSet)]
  exact (show 0 < μ Set.univ from by simp).trans_le (measure_mono fun x _ => (hp x).ne')

end Cut

theorem Proofs.lemma_4_2 : Lemma_4_2 := by
  intro d D C hS h hu
  constructor
  · intro β
    have hi := h.stationary hS hu β
    refine ⟨⟨_,hi,fun _ ht => h.invariant_unique hS hu ht hi⟩,hi,
      h.side_pos hS hi true (isOpen_lt continuous_const (dot_continuous _)) ?_,
      h.side_pos hS hi false (isOpen_lt (dot_continuous _) continuous_const) ?_⟩
    · intro x hx
      exact sub_pos.mp (zero_lt_one.trans_le hx)
    · intro x hx
      exact sub_pos.mp (zero_lt_one.trans_le hx)
  · intro R _
    obtain ⟨c,M,hc,hM,ht⟩ := h.stationary_square hS hu R
    exact ⟨c,M,hc,hM,fun β hb => (ht β hb).2⟩

end Whittle
