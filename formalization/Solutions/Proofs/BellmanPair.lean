/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RuleGain
public import Solutions.Proofs.FiniteBias

/-! # Bellman equality, uniqueness, and optimal actions at an arbitrary price -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Arm
variable {d : ℕ} {D : Arm d} {ν : ℝ} {f : Rule d} {z z' : ℝ × V d}

def control (hD : D.Stochastic) (ν : ℝ) : FinControl (State d) Bool where
  kernel a := single hD (fun _ => a)
  reward i a := D.r a i - ν * bit a

theorem bellman_iff : D.Bellman ν z ↔
    (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
    (∀ i a, D.charged ν z.2 i a ≤ z.1 + z.2 i) ∧
    ∃ f : Rule d, ∀ i, z.1 + z.2 i = D.charged ν z.2 i (f i) := by
  constructor
  · rintro ⟨hz,he⟩
    refine ⟨hz,fun i a => ?_,?_⟩
    · rw [he]
      cases a
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have ht (i) : ∃ a, z.1 + z.2 i = D.charged ν z.2 i a := by
        rw [he]
        rcases le_total (D.charged ν z.2 i false) (D.charged ν z.2 i true) with hl|hl
        · exact ⟨true,max_eq_right hl⟩
        · exact ⟨false,max_eq_left hl⟩
      exact Classical.axiomOfChoice ht
  · rintro ⟨hz,hle,f,hf⟩
    refine ⟨hz,fun i => le_antisymm ?_ (max_le (hle i _) (hle i _))⟩
    rw [hf]
    cases f i
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem Bellman.bound (hz : D.Bellman ν z) (i a) : D.charged ν z.2 i a ≤ z.1 + z.2 i :=
  (bellman_iff.mp hz).2.1 i a

theorem Bellman.selector (hz : D.Bellman ν z) : ∃ f, ruleEquation D ν f z := by
  obtain ⟨f,hf⟩ := (bellman_iff.mp hz).2.2
  exact ⟨f,hz.1,hf⟩

theorem rule_bellman (he : ruleEquation D ν f z)
    (hl : ∀ i a, D.charged ν z.2 i a ≤ z.1 + z.2 i) : D.Bellman ν z :=
  bellman_iff.mpr ⟨he.1,hl,f,he.2⟩

theorem bellman_exists (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) :
    ∃ z, D.Bellman ν z := by
  let x : State d := ⟨0,hD.1⟩
  obtain ⟨f,g,h,hg,he,hb⟩ := (control hD ν).adjusted
  have hc := (hR.positive hD f).constant (f := g) hg x
  let u := h - (fun _ => h x)
  refine ⟨(g x,vec u),bellman_iff.mpr ⟨?_,?_,f,?_⟩⟩
  · intro i hi
    have : i = x := Fin.ext hi
    exact sub_eq_zero.mpr (congrArg h this)
  · intro i a
    change (control hD ν).reward i a + ((control hD ν).kernel a).T u i ≤ g x + u i
    have hh := (hb i a).2
    rw [congrFun hc i] at hh
    unfold u
    rw [map_sub, FinChain.const, Pi.sub_apply,Pi.sub_apply]
    linarith
  · intro i
    change g x + u i = (control hD ν).reward i (f i) + ((control hD ν).chain f).T u i
    have hh := he i
    rw [congrFun hc i] at hh
    unfold u
    rw [map_sub, FinChain.const, Pi.sub_apply,Pi.sub_apply]
    linarith

theorem Bellman.gain_le (hz : D.Bellman ν z) (hD : D.Stochastic) (f : Rule d)
    {p : State d → ℝ} (hp : (single hD f).Balanced p) :
    ∑ i, p i * D.net ν f i ≤ z.1 :=
  hp.gain_le (h := z.2.ofLp) fun i => hz.bound i (f i)

theorem Bellman.attains (hz : D.Bellman ν z) (hD : D.Stochastic) (hR : D.Recurrent)
    {f : Rule d} {p : State d → ℝ} (hp : (single hD f).Balanced p) :
    ∑ i, p i * D.net ν f i = z.1 ↔ ruleEquation D ν f z := by
  exact ⟨fun he => ⟨hz.1,hp.tight (hR.positive hD f) (h := z.2.ofLp)
      (fun i => hz.bound i (f i)) he⟩,rule_gain hD hp⟩

theorem Bellman.gain_ge (hz : D.Bellman ν z) (hD : D.Stochastic)
    (he : ruleEquation D ν f z') : z'.1 ≤ z.1 := by
  let : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  obtain ⟨p,hp⟩ := (single hD f).stationary
  exact (rule_gain hD hp he).symm.trans_le (hz.gain_le hD f hp)

theorem Bellman.unique (hz : D.Bellman ν z) (hz' : D.Bellman ν z')
    (hD : D.Stochastic) (hR : D.Recurrent) : z = z' := by
  let : Nonempty (State d) := ⟨⟨0,hD.1⟩⟩
  obtain ⟨f,he⟩ := hz.selector
  obtain ⟨f',he'⟩ := hz'.selector
  obtain ⟨p,hp⟩ := (single hD f).stationary
  have hg := le_antisymm (hz'.gain_ge hD he) (hz.gain_ge hD he')
  exact (rule_pair hD hR ν f).unique he ((hz'.attains hD hR hp).mp
    ((rule_gain hD hp he).trans hg))

theorem gh_bellman (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) :
    D.Bellman ν (D.gh ν) := Classical.epsilon_spec (bellman_exists hD hR ν)

theorem Bellman.gh_eq (hz : D.Bellman ν z) (hD : D.Stochastic) (hR : D.Recurrent) :
    D.gh ν = z := (gh_bellman hD hR ν).unique hz hD hR

theorem optimalRule_iff (hD : D.Stochastic) (hR : D.Recurrent) :
    D.optimalRule ν f ↔ ruleEquation D ν f (D.gh ν) := by
  refine ⟨?_,fun he => ⟨_,gh_bellman hD hR _,he.2⟩⟩
  rintro ⟨z,hz,hf⟩
  rw [hz.gh_eq hD hR]
  exact ⟨hz.1,hf⟩

theorem optimal_exists (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) :
    ∃ f, D.optimalRule ν f := by
  obtain ⟨f,hf⟩ := (gh_bellman hD hR ν).selector
  exact ⟨f,(optimalRule_iff hD hR).mpr hf⟩

theorem optimalRule.action (hf : D.optimalRule ν f) (i : State d) :
    D.optimalAction ν i (f i) := by
  obtain ⟨z,hz,he⟩ := hf
  exact ⟨z,hz,he i⟩

theorem optimal_action_rule (i : State d) (a : Bool) :
    D.optimalAction ν i a ↔ ∃ f, D.optimalRule ν f ∧ f i = a := by
  constructor
  · rintro ⟨z,hz,ha⟩
    obtain ⟨f,hf⟩ := hz.selector
    refine ⟨Function.update f i a, ⟨z,hz,?_⟩,Function.update_self ..⟩
    intro j
    by_cases hj : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne hj, hf.2]
  · rintro ⟨f,hf,rfl⟩
    exact hf.action i

theorem slack_nonneg (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) (i a) :
    0 ≤ D.slack ν i a := sub_nonneg.mpr ((gh_bellman hD hR ν).bound i a)

theorem slack_iff (hD : D.Stochastic) (hR : D.Recurrent) (ν : ℝ) (i a) :
    D.slack ν i a = 0 ↔ D.optimalAction ν i a := by
  rw [slack, sub_eq_zero]
  refine ⟨fun he => ⟨_,gh_bellman hD hR _,he⟩,?_⟩
  rintro ⟨z,hz,he⟩
  rwa [hz.gh_eq hD hR]

theorem optimalRule_forall (hD : D.Stochastic) (hR : D.Recurrent) :
    D.optimalRule ν f ↔ ∀ i, D.optimalAction ν i (f i) := by
  refine ⟨optimalRule.action,fun h => ⟨_,gh_bellman hD hR _,fun i => ?_⟩⟩
  exact sub_eq_zero.mp ((slack_iff hD hR _ _ _).mpr (h i))

end Arm
end Whittle
