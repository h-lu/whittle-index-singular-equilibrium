/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CountStep

/-! # Real coordinates and integrals of finitely supported count laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {Y : Type*}

def lawOn (s : Finset Y) (w : Y → ℝ) (hp : ∀ x, 0 ≤ w x)
    (h : ∑ x ∈ s, w x = 1) (h0 : ∀ x ∉ s, w x = 0) : PMF Y :=
  PMF.ofFinset (fun x => ENNReal.ofReal (w x)) s
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp x), h, ENNReal.ofReal_one])
    (fun x hx => by simp [h0 _ hx])

@[simp] theorem lawOn_real (s : Finset Y) (w : Y → ℝ) (hp : ∀ x, 0 ≤ w x)
    (h : ∑ x ∈ s, w x = 1) (h0 : ∀ x ∉ s, w x = 0) (x : Y) :
    (lawOn s w hp h h0 x).toReal = w x := ENNReal.toReal_ofReal (hp x)

def OnSet (p : PMF Y) (s : Finset Y) : Prop := p.support ⊆ (s : Set Y)
namespace OnSet

variable {p : PMF Y} {s : Finset Y} (h : OnSet p s)
include h

theorem zero {y : Y} (hy : y ∉ s) : p y = 0 :=
  by_contra fun hh => hy (h ((p.mem_support_iff y).mpr hh))

theorem total : ∑ y ∈ s, (p y).toReal = 1 := by
  have hs : ∑ y ∈ s, p y = 1 := (tsum_eq_sum (fun _ hy => h.zero hy)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hs, ENNReal.toReal_one]

theorem tsum (f : Y → ℝ) :
    ∑' y, (p y).toReal * f y = ∑ y ∈ s, (p y).toReal * f y := by
  exact tsum_eq_sum fun _ hy => by rw [h.zero hy]; simp

section
variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable {E : Type*} [NormedAddCommGroup E]

theorem ae : ∀ᵐ y ∂p.toMeasure, y ∈ s := by
  rw [ae_iff]
  exact (p.toMeasure_apply_eq_zero_iff s.measurableSet.compl).mpr
    (Set.disjoint_left.mpr fun _ hy hn => hn (h hy))

theorem integrable (f : Y → E) : Integrable f p.toMeasure :=
  (IntegrableOn.finset (s := s)).integrable_of_ae_notMem_eq_zero
    (h.ae.mono fun _ hy hn => (hn hy).elim)

theorem integral [NormedSpace ℝ E] [CompleteSpace E] (f : Y → E) :
    ∫ y, f y ∂p.toMeasure = ∑ y ∈ s, (p y).toReal • f y := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
    (s := (s : Set Y)) (h.ae.mono fun _ hy hn => (hn hy).elim), setIntegral_finset s
        (h.integrable f).integrableOn]
  simp only [measureReal_def, p.toMeasure_apply_singleton _ (measurableSet_singleton _)]

theorem real (f : Y → ℝ) :
    ∫ y, f y ∂p.toMeasure = ∑ y ∈ s, (p y).toReal * f y := h.integral f

theorem test (f : Y → ℝ) :
    ∫ y, f y ∂p.toMeasure = ∑' y, (p y).toReal * f y := (h.real _).trans (h.tsum _).symm

theorem event (A : Set Y) (hA : MeasurableSet A) :
    p.toMeasure.real A = ∑ y ∈ s, (p y).toReal * A.indicator (fun _ => (1:ℝ)) y := by
  rw [← h.real, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

end
end OnSet

theorem pmf_real_zero {p : PMF Y} {y : Y} : (p y).toReal = 0 ↔ p y = 0 := by
  simp [ENNReal.toReal_eq_zero_iff, p.apply_ne_top y]

theorem pmf_real_pos {p : PMF Y} {y : Y} : 0 < (p y).toReal ↔ y ∈ p.support := by
  rw [lt_iff_le_and_ne, and_iff_right ENNReal.toReal_nonneg, ne_comm, Ne,
      pmf_real_zero, p.mem_support_iff]

variable {d : ℕ} {b : Budget} {D : Arm d}

def countSet (d : ℕ) (b : Budget) : Finset (Counts d) :=
  (univ : Finset (Pop d b)).image counts

@[simp] theorem mem_countSet {m : Counts d} : m ∈ countSet d b ↔ ValidCounts b m := by
  simp only [countSet, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨x,rfl⟩; exact counts_valid x, ValidCounts.lift⟩

def pairSet (d : ℕ) (b : Budget) : Finset (Counts d × Counts d) :=
  (univ : Finset (Pop d b × Move b)).image (fun z => (counts z.1, activeCounts z.1 z.2))

@[simp] theorem mem_pairSet {z : Counts d × Counts d} :
    z ∈ pairSet d b ↔ Feasible b z.1 z.2 := by
  simp only [pairSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x,a⟩,rfl⟩
    exact move_feasible x a
  · intro h
    obtain ⟨x,a,hx,ha⟩ := h.joint_lift
    exact ⟨(x,a),Prod.ext hx ha⟩

theorem Arm.Invariant.onSet {rank : State d → ℕ} {p : CountLaw d} (h : D.Invariant b rank p) :
    OnSet p (countSet d b) := fun _ hm => mem_countSet.mpr (h.1 _ hm)

theorem Arm.StationaryOccupation.onSet {p : PMF (Counts d × Counts d)}
    (h : D.StationaryOccupation b p) :
    OnSet p (pairSet d b) := fun _ hm => mem_pairSet.mpr (h.1 _ hm)

theorem Arm.count_test (D : Arm d) {m l : Counts d} (h : Feasible b m l) (f : Counts d → ℝ) :
    ∑ k ∈ countSet d b, D.countStep m l k * f k =
      ∑ z : Draws m l, D.drawWeight z * f (destinations z) := by
  obtain ⟨x,a,rfl,rfl⟩ := h.joint_lift
  refine Eq.trans (tsum_eq_sum (L := SummationFilter.unconditional _) (s := countSet d b) (f := fun k =>
    D.countStep (counts x) (activeCounts x a) k * f k) (fun k hk => ?_)).symm ?_
  · rw [D.count_invalid h (mt mem_countSet.mpr hk), zero_mul]
  · rw [← D.step_test]
    exact D.step_draw_test x a f

theorem Arm.count_sum {m l : Counts d} (hD : D.Stochastic) (h : Feasible b m l) :
    ∑ k ∈ countSet d b, D.countStep m l k = 1 := by
  rw [← Arm.count_total hD m l]
  exact (tsum_eq_sum fun _ hk => D.count_invalid h (mt mem_countSet.mpr hk)).symm

end Whittle
