/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RapidJets

/-! # Root coordinates for the first density correction and its uniform decay -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
variable {k d n : ℕ} {φ : V k → ℝ} {R : Roots d k} {C : Cut d} {D : Arm d}

def rowDeriv (R : Roots d k) (φ : V k → ℝ) (n : ℕ) (p : V d) (z : V k) :=
  ∑ l, p l * diagonal n φ z (R.readMap (e l-p))

theorem row_envelope (h : Rapid φ) (R : Roots d k) (n : ℕ) (p : V d) :
    ∃ A, Envelope (rowDeriv R φ n p) A := by
  choose a ha using fun l => (h.eval (fun _ : Fin n => R.readMap (e l-p))).envelope
  exact ⟨_,Envelope.sum fun l => (ha l).mul (le_refl |p l|)⟩

theorem Roots.Valid.row_pull (hR : R.Valid C D) (h : Rapid φ) (n : ℕ) (p : V d) (z : V k) :
    ∑ l, p l * diagonal n (φ ∘ R.coordinates) (R.lift z) (e l-p) =
      rowDeriv R φ n p z := by
  refine sum_congr rfl fun l _ => ?_
  change p l * iteratedFDeriv ℝ n (φ ∘ R.readMap) (R.lift z) (fun _ => e l-p) = _
  rw [R.readMap.iteratedFDeriv_comp_right h.smooth _ (by simp),
    show R.readMap (R.lift z) = z from hR.left z]
  rfl

theorem Roots.Valid.first_rows (hR : R.Valid C D) (hD : D.Stochastic)
    (h : Rapid φ) (x u : V d) (z : V k) :
    firstDensity C D R φ x u z =
      (∑ i, (x-u) i * rowDeriv R φ 2 (rowP C D i) z) / 2 -
      (∑ i, C.p i * rowDeriv R φ 3 (rowP C D i) z) / 6 := by
  rw [firstDensity,← mix2_deriv,← mix3_deriv]
  simp only [Cut.baseCov,rowP,← cat2_deriv (hD.2 _ _),← cat3_deriv,hR.row_pull h]

def baseDensity (C : Cut d) (D : Arm d) (R : Roots d k) (φ : V k → ℝ)
    (x u : V d) (t : ℝ) (z : V k) := φ z + t*firstDensity C D R φ x u z

theorem Roots.Valid.base_envelope (hR : R.Valid C D) (hS : D.Standard)
    (h : C.Singular D) (hp : Rapid φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x u t, 0 < t → t*size x u ≤ 1 →
      Envelope (baseDensity C D R φ x u t) A := by
  obtain ⟨A,ha⟩ := hp.envelope
  choose b hb using fun i => row_envelope hp R 2 (rowP C D i)
  choose c hc using fun i => row_envelope hp R 3 (rowP C D i)
  refine ⟨A+((∑ i, 1*b i)+(∑ i, 1*c i)),add_nonneg ha.nonneg
    (add_nonneg (sum_nonneg fun i _ => mul_nonneg zero_le_one (hb i).nonneg)
      (sum_nonneg fun i _ => mul_nonneg zero_le_one (hc i).nonneg)),?_⟩
  intro x u t ht hs
  have h₂ (i) : |t*(x-u) i/2| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<2),PiLp.sub_apply]
    linarith [mul_le_mul_of_nonneg_left (sub_size x u i) ht.le]
  have h₃ (i) : |-(t*C.p i/6)| ≤ 1 := by
    rw [abs_neg,abs_div,abs_mul,abs_of_pos ht,abs_of_nonneg (h.1.simplex.1 i),
      abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith [mul_le_mul_of_nonneg_left ((h.1.simplex.coord_le i).trans (size_one x u)) ht.le]
  have hh := ha.add ((Envelope.sum fun i => (hb i).mul (h₂ i)).add
    (Envelope.sum fun i => (hc i).mul (h₃ i)))
  convert hh using 1
  ext z
  simp only [baseDensity,hR.first_rows hS.1 hp,mul_sub,sum_div,mul_sum,
    neg_mul,sum_neg_distrib,← sub_eq_add_neg]
  congr 2 <;> exact sum_congr rfl fun _ _ => by ring

theorem second_envelope (hp : Rapid φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a : Coefficients k) M, (∀ j w, |a j w| ≤ M) →
      ∀ z, |secondDensity φ a z| * (1+‖z‖)^order k ≤ M*A := by
  choose b hb using fun (j : Fin 7) (w : Fin j.val → State k) =>
    (hp.eval (fun i => e (w i))).envelope
  refine ⟨∑ j, ∑ w, b j w,sum_nonneg fun j _ => sum_nonneg fun w _ => (hb j w).nonneg,?_⟩
  intro a M ha z
  have h := Envelope.sum fun j => Envelope.sum fun w => (hb j w).mul (ha j w)
  simpa only [secondDensity,mul_sum] using h.value z

end Support.Lattice
end Whittle
