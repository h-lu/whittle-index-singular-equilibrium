/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FourierTests

/-! # Characteristic functions of labeled products and categorical sums -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Fourier
variable {d : ℕ} {p : V d}

theorem labeled {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {w : I → J → ℝ} (hw : Draw.Rows w) (f : I → J → V d) (t : V d) :
    charFun (atoms (Draw.joint w) (fun y => ∑ i, f i (y i))) t =
      ∏ i, ∑ j, (w i j : ℂ) * phase t (f i j) := by
  rw [cf,atoms.integral hw.pos]
  rw [Fintype.prod_sum (fun i j => (w i j : ℂ) * phase t (f i j))]
  apply sum_congr rfl
  intro y _
  rw [Complex.real_smul,phase_sum,prod_mul_distrib,Draw.joint,Complex.ofReal_prod]

def single (p t : V d) := ∑ i, (p i : ℂ) * phase t (e i - p)

theorem category_prob (hp : simplex p) (n : ℕ) : IsProbabilityMeasure (categoryLaw p n) := by
  have hw : Draw.Rows (fun _ : Fin n => p.ofLp) := ⟨fun _ => hp.1, fun _ => hp.2⟩
  exact atoms.prob hw.pos hw.sum (fun y => ∑ i, (e (y i) - p))

theorem category_cf (hp : simplex p) (n : ℕ) (t : V d) :
    charFun (categoryLaw p n) t = single p t ^ n := by
  have hw : Draw.Rows (fun _ : Fin n => p.ofLp) := ⟨fun _ => hp.1,fun _ => hp.2⟩
  exact (labeled hw (fun _ i => e i - p) t).trans (by simp [single])

theorem single_mix (q t : V d) (i : State d) (a : ℝ) (he : p = a • e i + (1-a) • q) :
    single p t = (a : ℂ)*phase t ((1-a) • (e i - q)) +
      (1-a : ℂ)*(phase t ((-a) • (e i - q)) * single q t) := by
  have h (j : State d) : (p j : ℂ) = a * (e i j : ℂ) + (1-a : ℂ)*q j := by
    simp [he]
  unfold single
  simp_rw [h,add_mul]
  rw [sum_add_distrib]
  congr 1
  · have hi : e i - p = (1-a) • (e i - q) := by rw [he]; module
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [e_apply,hi]
    · intro j _ hj
      simp [e_apply,hj.symm]
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show e j - p = (-a) • (e i - q) + (e j - q) by rw [he]; module,phase_add]
    ring

theorem quad_cat (p t : V d) :
    quad (catCov p) t = (∑ i, p i * (t i)^2) - (dot t p)^2 := by
  unfold quad
  calc
    _ = ∑ i, (p i * (t i)^2 - t i * p i * dot t p) := by
      unfold dot
      apply sum_congr rfl
      intro i _
      rw [cat_apply,dot_comm p]
      unfold dot
      ring
    _ = _ := by rw [sum_sub_distrib,← sum_mul,dot,sq]

theorem quad_mix (q t : V d) (i : State d) (a : ℝ) (he : p = a • e i + (1-a) • q) :
    quad (catCov p) t = a*(1-a)*(dot t (e i-q))^2 + (1-a)*quad (catCov q) t := by
  rw [quad_cat,quad_cat,he,dot_add,dot_smul,dot_smul,dot_sub,dot_e]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum,e_apply,ite_mul]
  simp
  ring

end Fourier
end Whittle
