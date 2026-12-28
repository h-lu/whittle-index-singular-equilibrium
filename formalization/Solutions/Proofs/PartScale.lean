/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeightedDraws

/-! # Natural variance scales of the two parts of the actual count step -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d} {s : ℝ}

namespace Draw
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → V d} {a : I → ℝ}

theorem normalized_tail (hd : 0 < d) (hp : ∀ i, simplex (p i)) (hs : 0 < s)
    (ha : ∑ i, (a i)^2 ≤ s^2) :
    SquareTail ((atoms (joint (table p)) (centered p a)).map (fun z => s⁻¹ • z))
      (rate d) (bound d) := by
  let w := fun i => s⁻¹*a i
  have hw : ∑ i, (w i)^2 ≤ 1 := by
    simp only [w,mul_pow,← mul_sum,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact ha
  have he : (fun z => s⁻¹ • z) ∘ centered p a = centered p w := by
    funext x
    simp only [Function.comp_apply,centered,smul_sum,smul_smul,w]
  rw [atoms.map _ _ (show Measurable (fun z : V d => s⁻¹ • z) by fun_prop),he]
  exact weighted_tail hd hp hw

end Draw

namespace Trial

theorem part_energy (C : Cut d) (b : Budget) (m l : Counts d) (k : Bool) :
    (∑ i : Slot m l, (weight C b.t k i)^2) =
      ∑ i, fraction b (m,l) i (if k then !C.high i else C.high i) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  let u := if k then !C.high i else C.high i
  rw [sum_eq_single u]
  · simp only [weight,u,↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,b.t_sq,
      fraction,div_eq_mul_inv]
  · intro v _ hv
    apply sum_eq_zero
    intro j _
    have hh : weight C b.t k (⟨i,v,j⟩ : Slot m l) = 0 := ite_eq_right hv
    rw [hh,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · simp

theorem energy_le (C : Cut d) (hf : Feasible b m l) (k : Bool) :
    (∑ i : Slot m l, (weight C b.t k i)^2) ≤ 1 := by
  rw [part_energy,← fraction_total (z := (m,l)) hf]
  exact sum_le_sum fun i _ => single_le_sum (f := fraction b (m,l) i)
    (fun j _ => fraction_pos b m l i j) (mem_univ _)

theorem changed_energy (C : Cut d) (b : Budget) (m l : Counts d) :
    (∑ i : Slot m l, (weight C b.t true i)^2) ≤
      d * (b.t * size (C.X b m) (C.U b m l)) := by
  rw [part_energy]
  simpa only [↓reduceIte,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => fraction_small C b m l i)

theorem part_tail (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l) (k : Bool) :
    SquareTail (partLaw C D b m l k) (rate d) (bound d) := by
  rw [part_law]
  exact Draw.weighted_tail hD.1 (simple hD) (energy_le C hf k)

theorem changed_scale (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s^2 ≤ d*(b.t*size (C.X b m) (C.U b m l)) ∧
      SquareTail ((partLaw C D b m l true).map (fun z => s⁻¹ • z)) (rate d) (bound d) := by
  let v := min 1 (d*(b.t*size (C.X b m) (C.U b m l)))
  have ht := b.t_pos
  have hd := hD.1
  have hA := size_pos (C.X b m) (C.U b m l)
  have hv : 0 < v := by unfold v; positivity
  have hs := Real.sqrt_pos.mpr hv
  refine ⟨Real.sqrt v,hs,Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact min_le_left _ _⟩,
    (Real.sq_sqrt hv.le).trans_le (min_le_right _ _),?_⟩
  rw [part_law]
  exact Draw.normalized_tail hd (simple hD) hs
    ((le_min (energy_le C hf true) (changed_energy C b m l)).trans_eq (Real.sq_sqrt hv.le).symm)

end Trial
end Whittle
