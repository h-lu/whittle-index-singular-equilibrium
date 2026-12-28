/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DecisionDrift

/-! # Uniform exponential error at consecutive decision epochs for every implementation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R r : ℝ}

theorem Cut.Singular.tables (H : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ σ, C.Selects D ν (b.beta C.q) σ → ∀ k : ℕ, ∃ T, ValidTable C b σ r k T := by
  obtain ⟨_,r,_,hr,n,he⟩ := Proofs.integerRounding d D C ν hS H hs R hR
  refine ⟨r,hr,n,?_⟩
  intro b hn hw σ hσ k
  have hl (j : ℕ) (m : Counts d) : ∃ l, ValidCounts b m →
      (near C b r j m → NearRound C b m l (σ (C.X b m))) ∧
      (¬near C b r j m → FarRound C b m l) := by
    by_cases hm : ValidCounts b m
    · have ht := he b hn hw m hm
      by_cases hy : near C b r j m
      · obtain ⟨l,hl⟩ := (ht.2.2 hy.2 _ (hσ.2 _ (H.X_mem hm))).1
        exact ⟨l,fun _ => ⟨fun _ => hl,fun ha => (ha hy).elim⟩⟩
      · obtain ⟨l,hl⟩ := ht.1
        exact ⟨l,fun _ => ⟨fun ha => (hy ha).elim,fun _ => hl⟩⟩
    · exact ⟨m,fun hu => (hm hu).elim⟩
  choose T hT using hl
  exact ⟨T,fun j _ => hT j⟩

namespace Epoch
theorem mono {b : Budget} (C : Cut d) (hD : D.Stochastic) (π : Policy d b)
    (L : V d → ℝ) (s : ℝ) {c c' : ℝ} (hc : c ≤ c') (x : Pop d b) (n : ℕ) :
    nextError C D b π L s c x n ≤ nextError C D b π L s c' x n :=
  Arm.run_mono hD π (fun _ _ => radial_mono hc _) n [] x

end Epoch

open Epoch in
theorem Proofs.epoch : EpochGoal := by
  intro d D C ν hS H hs R hR
  obtain ⟨T⟩ := H.trackingData hS ν
  obtain ⟨a,v,M,s,ha,hM,hs₀,hs₁,hL⟩ := T.drift H hS hs hR
  obtain ⟨k,hk,hx⟩ := H.strong_return hS (show 0 < s/M^2 by positivity)
  obtain ⟨c,B,hc,hB,hf⟩ := far_bound H hS hR k
  obtain ⟨K,hK,hb⟩ := linear_bound (C.B D)
  obtain ⟨r,hr,n,he⟩ := H.tables hS hs hR
  let ε := min (scale 1 d (M*(1+K*d))) (scale c d M)
  let A := max M (max (exp 1 + 1 + bound d) (exp 1 + B + 1))
  have hm : M ≤ A := le_max_left _ _
  have hε : 0 < ε := lt_min (scale_pos one_pos hS.1.1 (by positivity))
    (scale_pos hc hS.1.1 hM)
  refine ⟨a,v,A,ε,r,s,ha,hM.trans_le hm,hε,hr,hs₀,hs₁,k,n,hk,?_⟩
  intro b hn hw β L
  have G := hL β hw
  refine ⟨?_,?_⟩
  · intro x hx
    exact ⟨(div_le_div_of_nonneg_left (by positivity) hM hm).trans (G.lower _ hx),
      (G.upper _ hx).trans (mul_le_mul_of_nonneg_right hm (by positivity))⟩
  intro σ hσ
  obtain ⟨U,hU⟩ := he b hn hw σ hσ k
  obtain ⟨π,hπ,_⟩ := Proofs.tableRealization d D C hS H b σ r k U hk.1 hU
  refine ⟨⟨π,hπ⟩,?_⟩
  intro π hp x y len
  change nextError C D b π L s ε x len ≤ A
  unfold len
  split
  next hy =>
    exact (Epoch.mono C hS.1 π L s (min_le_left _ _) x _).trans
      ((near_decision G H hS.1 hK hb hσ hp hy).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  next hy =>
    exact (Epoch.mono C hS.1 π L s (min_le_right _ _) x _).trans
      ((far_decision G H hS.1 hw hx hc hf (hp.far_path hk.1 x (lt_of_not_ge hy))).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

end Whittle
