/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FiniteLaw

/-! # Elementary disintegration on finite supports with specified null-state actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset

section
variable {X Y : Type*} {p : PMF X} {s : Finset X}

theorem pmf_map_on {f : X → Y} {t : Finset Y}
    (hf : ∀ x ∈ p.support, f x ∈ t) : OnSet (p.map f) t := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff f p y).mp hy
  exact hf x hx

theorem OnSet.map_sum (h : OnSet p s) [Fintype Y] (f : X → Y) (g : Y → ℝ) :
    ∑ y, (p.map f y).toReal * g y = ∑ x ∈ s, (p x).toReal * g (f x) := by
  classical
  have he (y : Y) : (p.map f y).toReal = ∑ x ∈ s, if y = f x then (p x).toReal else 0 := by
    rw [PMF.map_apply, tsum_eq_sum (s := s) (fun x hx => by simp [h.zero hx])]
    rw [ENNReal.toReal_sum (fun x _ => by split <;> simp [p.apply_ne_top])]
    exact sum_congr rfl fun x _ => by split <;> simp
  simp only [he, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem pmf_map_identity (p : PMF X) {f : X → Y} {g : Y → X}
    (h : ∀ x ∈ p.support, g (f x) = x) : (p.map f).map g = p := by
  classical
  rw [PMF.map_comp]
  ext x
  rw [PMF.map_apply]
  refine Eq.trans ?_ (tsum_ite_eq' x (fun y => p y))
  apply tsum_congr
  intro y
  by_cases hy : y ∈ p.support
  · rw [Function.comp_apply, h y hy]
  · simp [not_ne_iff.mp (mt (p.mem_support_iff y).mpr hy)]

theorem pmf_marginal (ρ : PMF (X × Y)) {s : Finset X} {t : Finset Y}
    (hρ : OnSet ρ (s ×ˢ t)) (x : X) :
    (ρ.map Prod.fst x).toReal = ∑ y ∈ t, (ρ (x,y)).toReal := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := s ×ˢ t) (by
      intro z hz; simp [hρ.zero hz]), sum_product, sum_eq_single x]
  · simp [ENNReal.toReal_sum (fun y _ => ρ.apply_ne_top (x,y))]
  · intro x' _ hx
    simp [Ne.symm hx]
  · intro hx
    exact sum_eq_zero fun y _ => by simp [hρ.zero (show (x,y) ∉ s ×ˢ t by simp [hx])]

theorem split_law {s : Finset X} {t : Finset Y} (ρ : PMF (X × Y)) (hρ : OnSet ρ (s ×ˢ t))
    (R : X → Y → Prop) (hR : ∀ z ∈ ρ.support, R z.1 z.2)
    (y₀ : X → Y) (hy : ∀ x ∈ s, y₀ x ∈ t ∧ R x (y₀ x)) :
    ∃ κ : X → PMF Y,
      (∀ x ∈ s, OnSet (κ x) t ∧ ∀ y ∈ (κ x).support, R x y) ∧
      ∀ x y, (ρ (x,y)).toReal = (ρ.map Prod.fst x).toReal * (κ x y).toReal := by
  classical
  have hex (x : X) : ∃ ν : PMF Y,
      (x ∈ s → OnSet ν t ∧ ∀ y ∈ ν.support, R x y) ∧
      ∀ y, (ρ (x,y)).toReal = (ρ.map Prod.fst x).toReal * (ν y).toReal := by
    by_cases hx : x ∈ (ρ.map Prod.fst).support
    · let a := (ρ.map Prod.fst x).toReal
      have ha : 0 < a := pmf_real_pos.mpr hx
      let w (y : Y) := (ρ (x,y)).toReal / a
      have hp (y) : 0 ≤ w y := div_nonneg ENNReal.toReal_nonneg ha.le
      have ht : ∑ y ∈ t, w y = 1 := by
        unfold w
        rw [← sum_div, ← pmf_marginal ρ hρ]
        exact div_self ha.ne'
      have h0 : ∀ y ∉ t, w y = 0 := by
        intro y hy
        simp [w,hρ.zero (show (x,y) ∉ s ×ˢ t by simp [hy])]
      let ν := lawOn t w hp ht h0
      have he (y : Y) : (ρ (x,y)).toReal = a * (ν y).toReal := by
        rw [show (ν y).toReal = w y from lawOn_real _ _ _ _ _ _]
        exact (mul_div_cancel₀ _ ha.ne').symm
      have hh (y : Y) (h : y ∈ ν.support) : (x,y) ∈ ρ.support :=
        pmf_real_pos.mp ((he y).symm ▸ mul_pos ha (pmf_real_pos.mpr h))
      exact ⟨ν,fun _ => ⟨fun _ h => (mem_product.mp (hρ (hh _ h))).2,
        fun _ h => hR _ (hh _ h)⟩,he⟩
    · refine ⟨PMF.pure (y₀ x), ?_, ?_⟩
      · intro hx
        simp [OnSet,hy x hx]
      · intro y
        have h0 := not_ne_iff.mp (mt ((ρ.map Prod.fst).mem_support_iff x).mpr hx)
        have h : ρ (x,y) = 0 := by
          by_contra hn
          exact hx ((PMF.mem_support_map_iff _ _ _).mpr ⟨(x,y),(ρ.mem_support_iff _).mpr hn,rfl⟩)
        simp [h,h0]
  choose κ hk he using hex
  exact ⟨κ,hk,he⟩

end
end Whittle
