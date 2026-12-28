/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LatticeFrequency
public import Solutions.Proofs.NormalScales

/-! # Gaussian decay of the full retained characteristic function on the frequency box -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
open Real (exp exp_pos exp_le_exp)
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {b : Budget} {m l : Counts d}

def rowP (C : Cut d) (D : Arm d) (i : State d) := D.row i (C.high i)

def copies (C : Cut d) (m l : Counts d) (i : State d) := groupSize m l i (C.high i)

theorem copy_fraction (C : Cut d) (hf : Feasible b m l) (i) :
    (copies C m l i : ℝ) * b.t^2 = C.p i + b.t * (C.X b m i - C.U b m l i) := by
  rw [b.t_sq,← div_eq_mul_inv]
  exact Trial.fraction_retained C hf i

theorem sub_size (x u : V d) (i) : |x i - u i| ≤ size x u := by
  unfold size
  linarith [abs_sub (x i) (u i),abs_coord x i,abs_coord u i]

theorem many_copies (hS : D.Standard) (h : C.Singular D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b m l, Feasible b m l →
      b.t * size (C.X b m) (C.U b m l) ≤ ε →
      ∀ i, C.p i ≤ 2*((copies C m l i : ℝ)*b.t^2) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => C.p i) ⟨C.j,mem_univ _⟩
  refine ⟨C.p j/2,half_pos (h.1.pos hS.1 hS.2.1 j),?_⟩
  intro b m l hf he i
  rw [copy_fraction C hf]
  have hp := (mul_le_mul_of_nonneg_left (sub_size (C.X b m) (C.U b m l) i) b.t_pos.le).trans he
  rw [← abs_of_pos b.t_pos,← abs_mul] at hp
  linarith only [(abs_le.mp hp).1,hj i (mem_univ i)]

theorem retained_product (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d) (u : V d) :
    charFun (partLaw C D b m l false) u =
      ∏ i, single (rowP C D i) (b.t • u) ^ copies C m l i := by
  have : ∀ i, IsProbabilityMeasure (Trial.rowLaw C D b m l false i) :=
    fun i => Trial.scaled_prob (hD.2 i _) _ _
  rw [Trial.part_sum C hD,sum_cf]
  exact prod_congr rfl fun i _ => Trial.scaled_cf (hD.2 i (C.high i)) _ _ _

theorem single_exp (p u : V d) : ‖single p u‖ ≤ exp (-(loss p u)/2) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold loss
  nlinarith [sq_nonneg (‖single p u‖-1)]

theorem product_loss (hD : D.Stochastic) (b : Budget) (m l : Counts d) (u : V d)
    (hp : ∀ i, C.p i ≤ 2*((copies C m l i : ℝ)*b.t^2)) :
    ‖charFun (partLaw C D b m l false) u‖ ≤
      exp (-(deficit C D (b.t • u)) / (4*b.t^2)) := by
  rw [retained_product C hD,norm_prod]
  simp only [norm_pow]
  refine (prod_le_prod₀ (f := fun i => ‖single (rowP C D i) (b.t • u)‖ ^ copies C m l i)
    (fun _ _ => by positivity) fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (single_exp _ _) (copies C m l i)).trans ?_
  simp_rw [← Real.exp_nat_mul,← Real.exp_sum,exp_le_exp]
  have := b.t_pos
  rw [le_div_iff₀ (by positivity),sum_mul,deficit,← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  have he := mul_le_mul_of_nonneg_right (hp i) (loss_pos (hD.2 i (C.high i)) (b.t • u))
  unfold rowP
  linarith only [he]

namespace Roots

def retainedCF (R : Roots d k) (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) :=
  scaledCF ((partLaw C D b m l false).map R.coordinates)

def normalCF (R : Roots d k) (C : Cut d) (D : Arm d) :=
  scaledCF ((C.noise D).map R.coordinates)

theorem normal_eq (R : Roots d k) (hD : D.Stochastic) (h : C.Singular D) (s : V k) :
    R.normalCF C D s = Complex.exp (-(quad (C.cov D) (R.freq s) : ℂ)/2) := by
  rw [normalCF,freq_char,Cut.noise,gaussian_cf (h.cov_psd hD)]

theorem Valid.decay (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ (∀ s, ‖R.normalCF C D s‖ ≤ exp (-c*‖s‖^2)) ∧
      ∀ b m l, Feasible b m l → b.t * size (C.X b m) (C.U b m l) ≤ ε →
        ∀ s ∈ box b.t, ‖R.retainedCF C D b m l s‖ ≤ exp (-c*‖s‖^2) := by
  obtain ⟨c,hc,hg,hf⟩ := hR.freq_lower hS h
  obtain ⟨ε,he,hp⟩ := many_copies hS h
  refine ⟨c/4,ε,by positivity,he,?_,?_⟩
  · intro s
    rw [R.normal_eq hS.1 h,Complex.norm_exp,exp_le_exp]
    simp only [Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re]
    linarith only [hg s,mul_nonneg hc.le (sq_nonneg ‖s‖)]
  intro b m l hm hu s hs
  rw [retainedCF,freq_char]
  refine (product_loss hS.1 b m l _ (hp b m l hm hu)).trans (exp_le_exp.mpr ?_)
  have ht := b.t_pos
  rw [div_le_iff₀ (by positivity)]
  linarith only [hf b.t ht s hs]

end Roots
end Support.Lattice
end Whittle
