/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProductVariance

/-! # Second-moment cost of changing a product distribution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Real
open Classical in
def indR (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem indR_yes {P : Prop} (h : P) : indR P = 1 := by simp [indR,h]
@[simp] theorem indR_no {P : Prop} (h : ¬P) : indR P = 0 := by simp [indR,h]
theorem indR_nn (P : Prop) : 0 ≤ indR P := by unfold indR; split <;> norm_num
theorem indR_le (P : Prop) : indR P ≤ 1 := by unfold indR; split <;> norm_num
theorem indR_mono {P Q : Prop} (h : P → Q) : indR P ≤ indR Q := by
  by_cases hp : P
  · rw [indR_yes (h hp)]; exact indR_le _
  · rw [indR_no hp]; exact indR_nn _
theorem indR_or (P Q : Prop) : indR (P ∨ Q) ≤ indR P + indR Q := by
  by_cases hp : P
  · exact (indR_le _).trans (by rw [indR_yes hp]; exact le_add_of_nonneg_right (indR_nn Q))
  simp [hp]

namespace Draw
variable {X : Type*} [Fintype X] {w : X → ℝ}

theorem half {f : X → ℝ} {a : ℝ} (hp : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (hn : ∀ x, 0 ≤ f x) (ha : 0 < a) (he : ∑ x, w x * f x ≤ a/2) :
    1/2 ≤ ∑ x, w x * indR (f x < a) := by
  have h : a ≤ (∑ x, w x * f x) + (∑ x, w x * indR (f x < a)) * a := by
    rw [sum_mul,← sum_add_distrib]
    have : (∑ x, w x * a) = a := by rw [← sum_mul,ht,one_mul]
    refine this.symm.trans_le (sum_le_sum fun x _ => ?_)
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x)
    by_cases hx : f x < a
    · rw [indR_yes hx,one_mul]
      exact le_add_of_nonneg_left (hn x)
    rw [indR_no hx,zero_mul,add_zero]
    exact le_of_not_gt hx
  apply le_of_mul_le_mul_right _ ha
  linarith

theorem lower {P : X → Prop} {f : X → ℝ} {c d : ℝ}
    (hp : ∀ x, 0 ≤ w x) (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x)
    (hd : d ≤ ∑ x, w x * indR (P x)) (he : ∀ x, P x → c ≤ f x) :
    d * c ≤ ∑ x, w x * f x := by
  refine (mul_le_mul_of_nonneg_right hd hc).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  by_cases hx : P x
  · rw [indR_yes hx,one_mul]; exact he x hx
  rw [indR_no hx,zero_mul]
  exact hf x

theorem transfer (hp : ∀ x, 0 < w x) {v : X → ℝ} {B : ℝ}
    (hB : 0 < B) (hcost : ∑ x, (v x)^2 / w x ≤ B)
    (P : X → Prop) (he : 1/2 ≤ ∑ x, v x * indR (P x)) :
    1/4 / B ≤ ∑ x, w x * indR (P x) := by
  let f := fun x => v x / √(w x)
  let g := fun x => √(w x) * indR (P x)
  have hf (x) : (f x)^2 = (v x)^2 / w x := by simp [f,div_pow,sq_sqrt (hp x).le]
  have hg (x) : (g x)^2 = w x * indR (P x) := by
    by_cases hx : P x <;> simp [g,hx,sq_sqrt (hp x).le]
  have hfg (x) : f x * g x = v x * indR (P x) := by
    unfold f g
    rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr (hp x)).ne']
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  simp_rw [hf,hg,hfg] at h
  rw [div_le_iff₀ hB,mul_comm _ B]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right hcost (sum_nonneg
    fun x _ => mul_nonneg (hp x).le (indR_nn _))))
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)^2) (pow_le_pow_left₀ (by norm_num) he _)

variable {b : Budget} {p q : Fin b.N → X → ℝ}

theorem cost (hp : Rows p) (hq : Rows q) {ε B : ℝ} (hε : 0 < ε)
    (hl : ∀ i j, ε ≤ p i j)
    (hb : ∀ i j, (q i j - p i j)^2 ≤ B / b.N) :
    ∑ y, (joint q y)^2 / joint p y ≤ exp (Fintype.card X * (B / ε)) := by
  let K := (Fintype.card X : ℝ) * (B / ε)
  have hn := b.N_real
  have aux (i) : ∑ j, (q i j)^2 / p i j ≤ exp (K / b.N) := by
    refine le_trans ?_ (add_one_le_exp _)
    have hd (j) : (q i j)^2 / p i j ≤ B / b.N / ε + (2 * q i j - p i j) := by
      have ht := hε.trans_le (hl i j)
      have h0 := (div_le_div_of_nonneg_left (sq_nonneg (q i j - p i j)) hε (hl i j)).trans
        (div_le_div_of_nonneg_right (hb i j) hε.le)
      convert add_le_add_left h0 (2 * q i j - p i j) using 1
      field_simp
      ring
    refine (sum_le_sum fun j _ => hd j).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib,← mul_sum,hq.total,hp.total]
    unfold K
    ring
  unfold joint
  simp only [← prod_pow,← prod_div_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin b.N => X) (fun i j => (q i j)^2 / p i j)]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (hp.nonneg i j)) (fun i _ => aux i)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,mul_div_cancel₀ _ hn.ne']

variable {I : Type*} [Fintype I] [DecidableEq I]

def mix (s : Finset I) (x y : I → X) := fun i => if i ∈ s then y i else x i

def swap (s : Finset I) : ((I → X) × (I → X)) ≃ ((I → X) × (I → X)) :=
  let f := fun z : (I → X) × (I → X) => (mix s z.1 z.2, mix s z.2 z.1)
  have hi : Function.Involutive f := by
    intro z
    ext i <;> by_cases h : i ∈ s <;> simp [h,f,mix]
  ⟨f,f,hi,hi⟩

theorem Rows.mix_test {v : I → X → ℝ} (hv : Rows v) (s : Finset I)
    (f : (I → X) → ℝ) :
    ∑ x, joint v x * f x =
      ∑ x, joint v x * ∑ y, joint v y * f (mix s x y) := by
  let F := fun z : (I → X) × (I → X) => joint v z.1 * joint v z.2 * f z.1
  have h : (∑ z, F z) = ∑ x, joint v x * f x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [F,← sum_mul,← mul_sum,hv.sum,mul_one]
  rw [← h,← (swap s).sum_comp F,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change joint v (mix s x y) * joint v (mix s y x) * f _ = _
  rw [← mul_assoc]
  apply congrArg (· * f _)
  rw [joint,joint,joint,joint,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [mix,hi,mul_comm]

end Draw
end Whittle
