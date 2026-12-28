/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Rays

/-! # Local homogeneity and a common halving time for finite affine pieces -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Dynamics
variable {d : ℕ} {F : V d → V d} {p : V d}

/-- Near the fixed point only regions containing it can be met. -/
theorem local_affine (hp : simplex p) (he : F p = p) (hf : Polyhedral F) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, simplex x → ‖x-p‖ < R → ∀ t ∈ Set.Icc (0:ℝ) 1,
      F (ray p x t) = ray p (F x) t := by
  obtain ⟨n,k,a,b,L,v,hc,ha⟩ := hf
  let P := fun j (x : V d) => ∀ i, dot (a j i) x ≤ b j i
  have hn : ∀ᶠ x in 𝓝 p, ∀ j, P j x → P j p := by
    apply eventually_all.mpr
    intro j
    by_cases hj : P j p
    · exact Eventually.of_forall fun _ _ => hj
    have h : IsClosed {x | P j x} := by
      simp only [P,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (dot_continuous _) continuous_const
    exact (h.isOpen_compl.eventually_mem (show p ∈ {x | P j x}ᶜ from hj)).mono
      fun _ hneg hpos => (hneg hpos).elim
  obtain ⟨R,hR,hn⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨R,hR,fun x hx hR' t ht => ?_⟩
  obtain ⟨j,hj⟩ := hc x hx
  have h₀ := hn (y := x) (by rwa [dist_eq_norm]) j hj
  have h₁ : P j (ray p x t) := by
    intro i
    rw [ray_combo,dot_add,dot_smul,dot_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h₀ i) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hj i) ht.1)).trans_eq ?_
    ring
  have hfix := (ha p hp j h₀).symm.trans he
  rw [ha _ (ray_simplex hp hx ht) j h₁, ha x hx j hj,ray,ray,map_add,map_smul,map_sub]
  have hd : L j x + v j - p = L j x - L j p := by
    conv_lhs => rw [← hfix]
    abel
  rw [hd,add_right_comm,hfix]

theorem scale_orbit (hp : simplex p) (he : F p = p) (hf : Polyhedral F)
    (hs : ∀ x, simplex x → simplex (F x)) (hb : StableAt F p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, simplex y → ‖y-p‖ < δ → ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ n : ℕ, F^[n] (ray p y t) = ray p (F^[n] y) t := by
  obtain ⟨R,hR,ha⟩ := local_affine hp he hf
  obtain ⟨δ,hδ,hd⟩ := hb R hR
  refine ⟨δ,hδ,fun y hy h t ht n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact ha _ (iterate_simplex hs n hy) (hd y hy h n) _ ht

theorem halving (hp : simplex p) (he : F p = p)
    (hc : ContinuousOn F {m | simplex m}) (hs : ∀ m, simplex m → simplex (F m))
    (hf : Polyhedral F) (hu : UniformTo F p) : HalfStep F p := by
  obtain ⟨δ,hδ,hscale⟩ := scale_orbit hp he hf hs (hu.stable hp he hc hs)
  obtain ⟨R,hR,hRay⟩ := ray_extend hp
  obtain ⟨r,hr,h₁⟩ := exists_between (lt_min hδ hR)
  obtain ⟨hd,hR'⟩ := lt_min_iff.mp h₁
  obtain ⟨n,h⟩ := hu (r/2) (by positivity)
  have hh := h (n+1) (Nat.le_succ n)
  refine ⟨n+1,Nat.succ_pos _,fun m hm => ?_⟩
  rcases le_total r ‖m-p‖ with hl|hl
  · exact (hh m hm).le.trans (by gcongr)
  rcases hRay r hr hR' m hm hl with rfl|⟨y,t,hy,hy',ht,rfl⟩
  · simp [Function.iterate_fixed he]
  rw [hscale y hy (hy'.trans_lt hd) t ht,ray_norm _ _ ht.1,ray_norm _ _ ht.1,hy',mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hh y hy).le ht.1

end Dynamics

theorem Proofs.lemma_2_3 : Lemma_2_3 := fun _ _ _ => Dynamics.halving

end Whittle
