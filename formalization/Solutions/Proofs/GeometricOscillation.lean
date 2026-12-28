/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeightedOscillation

/-! # Geometric decay of weighted oscillation uniformly on bounded parameter sets -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {k : ℕ} {L P a R : ℝ}

theorem Gauge.contraction (hg : C.Gauge D k L P a) (h : C.Singular D) (hD : D.Stochastic)
    (hr : C.Rank D) (hR : 0 < R) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ r < 1 ∧
      ∀ β : ℝ, |β| ≤ R → ∀ K b : ℝ, 0 ≤ K → ∀ g : V d → ℝ,
        C.Around D k B K b g → C.Factors D g → Continuous g →
        (∀ x, Integrable (fun z => g (x+z)) (C.noise D)) →
        ∃ b', C.Around D k B (K*r) b' (C.Q D β g) := by
  have hL := zero_le_one.trans hg.Lip
  have hA := C.driftConstant_nonneg D (zero_le_one.trans hg.beta) hR.le
  obtain ⟨H,hH,hb⟩ := weights_for_contraction hg.nonneg hg.lt hL hA
  obtain ⟨σ,hf,hp,hσ,hz,hs⟩ := hr.minor h hD hR.le hH.le
  have he : 0 < σ.real Set.univ := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have he' : σ.real Set.univ ≤ 1 := by
    have ht := ENNReal.toReal_mono (measure_ne_top _ _) (hσ Set.univ)
    simpa [measureReal_def] using ht
  obtain ⟨B,r,hB,hr,hr',hineq⟩ := hb _ he he'
  refine ⟨B,r,hB,hr,hr',?_⟩
  intro β hβ K b hK g ht hf hc hi
  let e := ∫ z, g z - b ∂σ
  refine ⟨b+e,?_⟩
  intro x hx
  rw [← sub_sub, mul_assoc K r]
  have hq := hineq (C.gauge D k x) ((norm_nonneg _).trans (hg.lower x))
  rcases le_total (C.gauge D k x) H with hh|hh
  · obtain ⟨s,hs',hp',hl⟩ := hs β hβ x ((hg.lower x).trans hh)
    exact (hg.common_part h hD hR.le hβ hx hK ht (hi _) hf hc hσ hs' hp' hl).trans
      (mul_le_mul_of_nonneg_left hq.1 hK)
  · refine (abs_sub _ _).trans ((add_le_add
      (hg.whole h hD hR.le hβ hx hK ht (hi _))
      (hg.center_bound h hD hK ht hσ hz)).trans ?_)
    rw [mul_assoc K (B+L),← mul_add]
    exact mul_le_mul_of_nonneg_left (hq.2 hh) hK

theorem Gauge.oscillation (hg : C.Gauge D k L P a) (h : C.Singular D)
    (hD : D.Stochastic) (hr : C.Rank D) (hR : 0 < R) (ν : ℝ) :
    ∃ B K r : ℝ, 1 ≤ B ∧ 0 < K ∧ 0 < r ∧ r < 1 ∧
      ∀ β : ℝ, |β| ≤ R → ∀ n, ∃ b, C.Around D k B (K*r^n) b (C.rewardIter D ν n β) := by
  obtain ⟨B,r,hB,hp,hl,ht⟩ := hg.contraction h hD hr hR
  obtain ⟨K,hw⟩ := C.wCost_lip D ν
  have hK := hw.pos
  refine ⟨B,K+1,r,hB,by positivity,hp,hl,?_⟩
  intro β hβ n
  induction n with
  | zero =>
    refine ⟨C.wCost D ν β 0,?_⟩
    intro x _
    rw [pow_zero,mul_one]
    have ha := hw.fixed β x 0
    rw [sub_zero] at ha
    exact ha.trans (mul_le_mul (by linarith) ((hg.lower _).trans
      (le_add_of_nonneg_left (zero_le_one.trans hB))) (norm_nonneg _) (by positivity))
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨_,hm⟩ := C.reward_lip D ν n
    rw [reward_succ,pow_succ,← mul_assoc]
    exact ht β hβ _ b (by positivity) _ hb (h.reward_proj hD _ _ _) (hm.continuous β)
      (hm.shift (C.noise_int D) β)

end Cut
end Whittle
