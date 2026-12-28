/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TimedMoment

/-! # Ordinary-time Gaussian tails for all timed invariant laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed
open Real (exp exp_le_exp)

theorem Proofs.returnTail : ReturnTailGoal := by
  intro d D C ν hS H hs R hR
  obtain ⟨a,v,M,c,r,s,_,hM,hc,hr,hs₀,hs₁,k,n,hk,he⟩ := Proofs.epoch d D C ν hS H hs R hR
  obtain ⟨K,hK,hg⟩ := H.near_size hS hs hR
  let e := c*(1-s)^2
  let A := e*(r/M)^2
  let u := min (A/16) (e/(K*M)^2)
  have h₀ := sub_pos.mpr hs₁
  have h₁ : 0 < e := by unfold e; positivity
  have h₂ : 0 < A := by unfold A; positivity
  have h₃ : 0 < u := by unfold u; positivity
  have h₄ : u*16 ≤ A := (le_div_iff₀ (by norm_num)).mp (min_le_left _ _)
  have h₅ : u*(K*M)^2 ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨u,M+M*k,r,h₃,by positivity,hr,k,n,hk,?_⟩
  intro b hn hw σ hσ
  let L := lyapunov C D ν (b.beta C.q) a v
  have hl (x) (hx : x ∈ tangent d) : (1+‖x‖)/M ≤ L x := ((he b hn hw).1 x hx).1
  obtain ⟨⟨π,hπ⟩,hp⟩ := (he b hn hw).2 σ hσ
  constructor
  · have hf (j : ℕ) (m : Counts d) : ∃ l, ValidCounts b m →
        (near C b r j m → NearRound C b m l (σ (C.X b m))) ∧
        (¬near C b r j m → FarRound C b m l) := by
      by_cases hm : ValidCounts b m
      · by_cases hy : near C b r j m
        · obtain ⟨x,rfl⟩ := hm.lift
          obtain ⟨α,hα⟩ := (π [] x).support_nonempty
          exact ⟨_,fun _ => ⟨fun _ => hπ.near_round (hist := []) rfl hy.2 hα,
            fun h => (h hy).elim⟩⟩
        · obtain ⟨l,hf⟩ := H.far_exists hS hm
          exact ⟨l,fun _ => ⟨fun h => (hy h).elim,fun _ => hf⟩⟩
      · exact ⟨m,fun h => (hm h).elim⟩
    choose T hT using hf
    exact ⟨T,fun j _ => hT j⟩
  intro T hT ρ hρ
  obtain ⟨π',hπ',hu,_⟩ := Proofs.tableRealization d D C hS H b σ r k T hk.1 hT
  have hpos (m : Counts d) (hm : ValidCounts b m) : 0 ≤ L (C.X b m) :=
    (show 0 ≤ (1+‖C.X b m‖)/M by positivity).trans (hl _ (H.X_mem hm))
  have hi : ∫ z, decision (Epoch.weight C b L e) z ∂ρ.toMeasure ≤ M :=
    Epoch.moment hS.1 hs₀ hs₁ hc hM hpos (hp π' hπ') hk.1 hu hρ
  have hb := hρ.rare hS.1 hk.1 hT hr h₁ hM hl H hi
  refine ⟨hb.trans ?_,hρ.ordinary H hT hM hK h₃ h₄ h₅ hl (hg b hw σ hσ) hi hb⟩
  have hx : -(e*(r/M)^2) ≤ -u := neg_le_neg (by change u ≤ A; linarith)
  exact mul_le_mul (le_add_of_nonneg_left hM.le)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx b.N_real.le)) (by positivity) (by positivity)

end Whittle
