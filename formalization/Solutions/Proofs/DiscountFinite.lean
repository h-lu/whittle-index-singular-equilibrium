/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ChainLimits
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Discounted Bellman selection on finite state and action spaces (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]

/-- At each state choose one of a finite family of rows. -/
structure FinControl (X A : Type*) [Fintype X] where
  kernel : A → FinChain X
  reward : X → A → ℝ

namespace FinControl
variable (D : FinControl X A)

def chain (f : X → A) : FinChain X where
  P i := (D.kernel (f i)).P i
  nonneg i := (D.kernel (f i)).nonneg i
  total i := (D.kernel (f i)).total i

omit [Fintype A] [Nonempty A] in
theorem eval (f : X → A) (v : X → ℝ) (i : X) :
    (D.chain f).T v i = (D.kernel (f i)).T v i := rfl

def offer (θ : ℝ) (u : X → ℝ) (i : X) (a : A) :=
  D.reward i a + θ * (D.kernel a).T u i

def best (θ : ℝ) (u : X → ℝ) (i : X) : ℝ :=
  sSup (Set.range (D.offer θ u i))

theorem best_attained (θ : ℝ) (u : X → ℝ) (i : X) :
    ∃ a, D.best θ u i = D.offer θ u i a ∧ ∀ a', D.offer θ u i a' ≤ D.best θ u i := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (D.offer θ u i) univ_nonempty
  have hm : IsGreatest (Set.range (D.offer θ u i)) (D.offer θ u i a) :=
    ⟨⟨a,rfl⟩, by rintro _ ⟨a',rfl⟩; exact ha a' (mem_univ _)⟩
  exact ⟨a, hm.csSup_eq, fun a' => (ha a' (mem_univ _)).trans_eq hm.csSup_eq.symm⟩

theorem best_diff {θ : ℝ} (hθ : 0 ≤ θ) (u v : X → ℝ) (i : X) :
    D.best θ u i - D.best θ v i ≤ θ * dist u v := by
  obtain ⟨a,ha,_⟩ := D.best_attained θ u i
  obtain ⟨_,_,hb⟩ := D.best_attained θ v i
  apply le_trans (sub_le_sub (le_of_eq ha) (hb a))
  unfold offer
  rw [add_sub_add_left_eq_sub, ← mul_sub, dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ hθ
  have h := (norm_le_pi_norm ((D.kernel a).T (u - v)) i).trans ((D.kernel a).norm_le _)
  rw [map_sub, Pi.sub_apply, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem best_contracts {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ < 1) :
    ContractingWith ⟨θ,hθ⟩ (D.best θ) := by
  refine ⟨h1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  change dist _ _ ≤ θ * dist u v
  refine (dist_pi_le_iff (mul_nonneg hθ dist_nonneg)).mpr fun i => ?_
  rw [Real.dist_eq, abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr (by
    have := D.best_diff hθ v u i
    rw [dist_comm] at this
    change D.best θ v i ≤ D.best θ u i + θ * dist u v
    linarith), D.best_diff hθ _ _ _⟩

def Discount (δ : ℝ) (f : X → A) (v : X → ℝ) : Prop :=
  v = (fun i => D.reward i (f i)) + (1-δ) • (D.chain f).T v ∧
  ∀ i a, D.reward i a + (1-δ) * (D.kernel a).T v i ≤ v i

theorem discounted {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ f v, D.Discount δ f v := by
  have hc := D.best_contracts (sub_nonneg.mpr h1.le) (sub_lt_self 1 hδ)
  let v := hc.fixedPoint (D.best (1-δ))
  have hv : D.best (1-δ) v = v := hc.fixedPoint_isFixedPt
  choose f hf hb using D.best_attained (1-δ) v
  refine ⟨f,v,?_,?_⟩
  · ext i
    exact (congrFun hv i).symm.trans (hf i)
  · exact fun i a => (hb i a).trans_eq (congrFun hv i)

theorem common_rule :
    ∃ (f : X → A) (δ : ℕ → ℝ) (v : ℕ → X → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ n, 0 < δ n ∧ δ n < 1 ∧ D.Discount (δ n) f (v n) := by
  classical
  have hf : ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ f, 0 < δ ∧ δ < 1 ∧ ∃ v, D.Discount δ f v := by
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with δ hδ
    obtain ⟨f,v,hv⟩ := D.discounted hδ.1 hδ.2
    exact ⟨f,hδ.1,hδ.2,v,hv⟩
  obtain ⟨f,hf⟩ := frequently_exists.mp hf
  obtain ⟨δ,hδ,he⟩ := exists_seq_forall_of_frequently hf
  choose v hv using fun n => (he n).2.2
  exact ⟨f,δ,v,hδ.mono_right nhdsWithin_le_nhds,fun n => ⟨(he n).1,(he n).2.1,hv n⟩⟩

end FinControl
end Whittle
