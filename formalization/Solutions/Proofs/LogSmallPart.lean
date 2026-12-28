/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogTilt

/-! # A uniform small-ball estimate on a sparse block of labels -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Real Draw Support Support.Logarithmic

theorem Draw.half_norm {X E : Type*} [Fintype X] [NormedAddCommGroup E] {f : X → E}
    {w : X → ℝ} {r : ℝ} (hp : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) (hr : 0 < r)
    (he : ∑ x, w x * ‖f x‖^2 ≤ r^2/2) :
    1/2 ≤ ∑ x, w x * indR (‖f x‖ < r) := by
  have h := half hp ht (fun x => sq_nonneg ‖f x‖) (by positivity : 0 < r^2) he
  simpa only [sq_lt_sq,abs_norm,abs_of_pos hr] using h

namespace LogArm
variable {b : Budget}

theorem noise_typical {p : Table b} (hp : Rows p) (s : Finset (Fin b.N)) :
    1/2 ≤ ∑ y, joint p y * indR (‖noise p s y‖ < 4) := by
  apply half_norm hp.pos hp.sum (by norm_num)
  refine (noise_second hp s).trans ?_
  rw [div_le_iff₀ b.N_real]
  have h : (s.card : ℝ) ≤ b.N := by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin _)
  linarith

theorem sparse (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N →
      ∃ s : Finset (Fin b.N), ∀ p : Table b, Rows p → (∀ i j, ε ≤ p i j) →
      ∀ z : V 2, ‖z‖ ≤ R → c ≤ ∑ y, joint p y * indR (‖noise p s y - z‖ < r) := by
  let δ := min 1 (r^2/16)
  have hd : 0 < δ := by unfold δ; positivity
  let D := 2 * R / δ
  have hD : 0 < D := by unfold D; positivity
  let B := exp (Fintype.card (State 4) * ((2*D)^2 / ε))
  have hB : 0 < B := exp_pos _
  have hε := ε_pos
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (2/δ) ((2*D/ε)^2))
  refine ⟨1/4 / B,by positivity,n₀,?_⟩
  intro b hn
  have h := hn₀.le.trans (show (n₀:ℝ) ≤ b.N by exact_mod_cast hn)
  have hb := b.N_real
  have ht := b.sqrt_pos
  have hl : 2 ≤ δ * b.N := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_left _ _).trans h)
  have hu : 2*D/ε ≤ √b.N :=
    (le_sqrt (by positivity) hb.le).mpr ((le_max_right _ _).trans h)
  have hm := Nat.floor_le (mul_nonneg hd.le hb.le)
  have hk : ⌊δ * b.N⌋₊ ≤ (univ : Finset (Fin b.N)).card := by
    rw [card_univ,Fintype.card_fin]
    have : ((⌊δ * b.N⌋₊ : ℕ) : ℝ) ≤ b.N := hm.trans
      (mul_le_of_le_one_left hb.le (min_le_left _ _))
    exact_mod_cast this
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq hk
  have hsl : δ * b.N / 2 ≤ s.card := by rw [hs]; linarith [Nat.lt_floor_add_one (δ*b.N)]
  have hsc : (0:ℝ) < s.card := lt_of_lt_of_le (by positivity) hsl
  have hsu : 8 * s.card / b.N ≤ r^2 / 2 := by
    rw [div_le_iff₀ hb,hs]
    linarith [mul_le_mul_of_nonneg_right (show δ ≤ r^2/16 from min_le_right _ _) hb.le]
  refine ⟨s,?_⟩
  intro p hp hmin z hz
  let u := shiftTo s z
  have hd' : ‖u‖ ≤ D / √b.N := shiftTo_bound hd hsl hz
  have hu' : 2 * ‖u‖ ≤ ε := by
    refine (mul_le_mul_of_nonneg_left hd' (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ ht,mul_comm ε]
    exact (div_le_iff₀ hε).mp hu
  have hq := tilt_ok hp hmin hu'
  refine transfer (fun y => prod_pos (fun i _ => hε.trans_le (hmin i (y i)))) hB
    (tilt_cost hp hmin hu' hd') _ ?_
  have hi : (b.t * s.card) • u = z :=
    smul_inv_smul₀ (mul_pos b.t_pos hsc).ne' _
  have hr' := half_norm hq.pos hq.sum hr ((noise_second hq s).trans hsu)
  simpa only [noise_shift,hi] using hr'

end LogArm
end Whittle
