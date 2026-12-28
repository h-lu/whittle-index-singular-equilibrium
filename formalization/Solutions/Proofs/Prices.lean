/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BellmanPair

/-! # Closed price intervals and continuity of the normalized Bellman pair (§2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Arm
variable {d : ℕ} {D : Arm d} {f : Rule d} {ν μ : ℝ} {z w : ℝ × V d}

theorem charged_combo (D : Arm d) (ν μ : ℝ) (h u : V d) (i a)
    {s t : ℝ} (hst : s + t = 1) :
    D.charged (s • ν + t • μ) (s • h + t • u) i a =
      s * D.charged ν h i a + t * D.charged μ u i a := by
  simp only [charged,dot_add,dot_smul,smul_eq_mul]
  linear_combination -D.r a i * hst

theorem rule_combo (hz : ruleEquation D ν f z) (hw : ruleEquation D μ f w)
    {s t : ℝ} (hst : s + t = 1) :
    ruleEquation D (s • ν + t • μ) f (s • z + t • w) := by
  constructor
  · intro i hi
    simp [hz.1 i hi,hw.1 i hi]
  · intro i
    rw [Prod.snd_add,Prod.smul_snd,Prod.smul_snd,charged_combo _ _ _ _ _ _ _ hst,
      ← hz.2,← hw.2]
    simp only [Prod.fst_add,Prod.smul_fst, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring

theorem affine_policy (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    ∃ a b : ℝ × V d, ∀ ν : ℝ, ruleEquation D ν f (ν • a + b) := by
  obtain ⟨z,hz,_⟩ := rule_pair hD hR 1 f
  obtain ⟨w,hw,_⟩ := rule_pair hD hR 0 f
  refine ⟨z-w,w,fun ν => ?_⟩
  have h := rule_combo hz hw (s := ν) (t := 1-ν) (by ring)
  rw [smul_zero,add_zero,smul_eq_mul,mul_one] at h
  rwa [show ν • (z-w) + w = ν • z + (1-ν) • w by
    rw [smul_sub,sub_smul,one_smul]; abel]

theorem rule_convex (D : Arm d) (f : Rule d) : Convex ℝ {ν | D.optimalRule ν f} := by
  rintro ν ⟨z,hz,hf⟩ μ ⟨w,hw,hg⟩ s t hs ht hst
  have h := rule_combo (z := z) (w := w) (D := D) (ν := ν) (μ := μ) (f := f)
    ⟨hz.1,hf⟩ ⟨hw.1,hg⟩ hst
  refine ⟨_,rule_bellman h ?_,h.2⟩
  intro i a
  rw [Prod.snd_add,Prod.smul_snd,Prod.smul_snd,charged_combo _ _ _ _ _ _ _ hst]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hz.bound i a) hs)
    (mul_le_mul_of_nonneg_left (hw.bound i a) ht)).trans_eq ?_
  simp only [Prod.fst_add,Prod.smul_fst,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem charged_continuous (D : Arm d) {u : ℝ → V d} (hu : Continuous u) (i a) :
    Continuous (fun ν => D.charged ν (u ν) i a) :=
  (continuous_const.sub (continuous_id.mul continuous_const)).add
    ((dot_continuous _).comp hu)

theorem price_interval (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    IsClosed {ν | D.optimalRule ν f} ∧ Convex ℝ {ν | D.optimalRule ν f} ∧
    ∃ a b : ℝ × V d, ∀ ν, D.optimalRule ν f → D.gh ν = ν • a + b := by
  obtain ⟨a,b,he⟩ := affine_policy hD hR f
  let z := fun ν : ℝ => ν • a + b
  have hcont : Continuous z := (continuous_id.smul continuous_const).add continuous_const
  have ha (ν : ℝ) (hf : D.optimalRule ν f) : D.gh ν = z ν :=
    (rule_pair hD hR ν f).unique ((optimalRule_iff hD hR).mp hf) (he ν)
  refine ⟨?_,D.rule_convex f,a,b,ha⟩
  have hset : {ν | D.optimalRule ν f} =
      ⋂ i, ⋂ u, {ν | D.charged ν (z ν).2 i u ≤ (z ν).1 + (z ν).2 i} := by
    ext ν
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · intro hf i u
      rw [← ha ν hf]
      exact (gh_bellman hD hR ν).bound i u
    · exact fun hl => ⟨_,rule_bellman (he ν) hl,(he ν).2⟩
  rw [hset]
  exact isClosed_iInter fun i => isClosed_iInter fun u =>
    isClosed_le (D.charged_continuous hcont.snd i u)
      (hcont.fst.add ((coord_continuous i).comp hcont.snd))

theorem gh_continuous (hD : D.Stochastic) (hR : D.Recurrent) : Continuous D.gh := by
  choose a b h using fun f => (price_interval hD hR f).2.2
  rw [continuous_iff_isClosed]
  intro s hs
  have he : D.gh ⁻¹' s = ⋃ f : Rule d,
      {ν | D.optimalRule ν f} ∩ ((fun ν : ℝ => ν • a f + b f) ⁻¹' s) := by
    ext ν
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · intro hv
      obtain ⟨f,hf⟩ := optimal_exists hD hR ν
      exact ⟨f,hf,(h f ν hf) ▸ hv⟩
    · rintro ⟨f,hf,hv⟩
      rwa [h f ν hf]
  rw [he]
  exact isClosed_iUnion_of_finite fun f => (price_interval hD hR f).1.inter
    (hs.preimage ((continuous_id.smul continuous_const).add continuous_const))

theorem slack_continuous (hD : D.Stochastic) (hR : D.Recurrent) (i : State d) (a : Bool) :
    Continuous (fun ν => D.slack ν i a) := by
  have h := gh_continuous hD hR
  exact (h.fst.add ((coord_continuous i).comp h.snd)).sub (D.charged_continuous h.snd i a)

end Arm

theorem Proofs.bellman : BellmanGoal := by
  intro d D hD hR
  refine ⟨Arm.gh_continuous hD hR,Arm.price_interval hD hR,fun ν => ?_⟩
  have hz := Arm.gh_bellman hD hR ν
  exact ⟨⟨_,hz,fun z he => he.unique hz hD hR⟩,hz,Arm.optimal_exists hD hR ν,
    fun i a => ⟨Arm.slack_nonneg hD hR ν i a,Arm.slack_iff hD hR ν i a,
      Arm.optimal_action_rule _ _⟩⟩

end Whittle
