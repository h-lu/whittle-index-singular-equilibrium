/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.InvariantTranslate

/-! # Prescribing a finite sign sequence after the observation delay -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {β M : ℝ} {n : ℕ} {x y : V d}

def arrivals (C : Cut d) (D : Arm d) (β : ℝ) : ℕ → V d → V d → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ z ∈ C.noiseSpace D, C.arrivals D β k (C.f D β x + z) y

def side (C : Cut d) (β M : ℝ) (a : Bool) (x : V d) :=
  if a then M ≤ dot C.H x - β else M ≤ β - dot C.H x

def signs (C : Cut d) (D : Arm d) (β M : ℝ) : List Bool → V d → Prop
  | [], _ => True
  | a::w, x => C.side β M a x ∧ ∃ z ∈ C.noiseSpace D, C.signs D β M w (C.f D β x + z)

theorem arrivals_zero (C : Cut d) (D : Arm d) (β : ℝ) (n : ℕ) (x : V d) :
    C.arrivals D β n x ((C.f D β)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ⟨0,Submodule.zero_mem _,by rw [add_zero]; exact ih _⟩

theorem arrivals_pred (ht : C.arrivals D β (n+1) x y) :
    ∃ v, C.arrivals D β n x v ∧ ∃ z ∈ C.noiseSpace D, C.f D β v + z = y := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl,ht⟩
  | succ n ih =>
    obtain ⟨z,hz,hy⟩ := ht
    obtain ⟨v,hv,he⟩ := ih hy
    exact ⟨v,⟨z,hz,hv⟩,he⟩

theorem delay_sub (C : Cut d) (D : Arm d) (β : ℝ) (u x : V d)
    (n : ℕ) (h : ∀ k < n, dot C.H ((C.A D ^ k) u) = 0) :
    (C.f D β)^[n] (x+u) - (C.f D β)^[n] x = (C.A D ^ n) u := by
  have he (x : V d) (j : ℕ) : forced C D β (fun _ => 0) x j = (C.f D β)^[j] x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [forced,add_zero,ih,Function.iterate_succ_apply']
  rw [← he,← he,C.forced_sub D β _ _ _ n h]

theorem arrivals_obs (ht : C.arrivals D β n x y)
    (hm : ∀ k < n, ∀ u ∈ C.noiseSpace D, dot C.H ((C.A D ^ k) u) = 0) :
    dot C.H y = dot C.H ((C.f D β)^[n] x) := by
  induction n generalizing x with
  | zero => exact congrArg (dot C.H) ht.symm
  | succ n ih =>
    obtain ⟨z,hz,hy⟩ := ht
    rw [ih hy (fun k hk => hm k (by omega)),Function.iterate_succ_apply (C.f D β) n x]
    apply sub_eq_zero.mp
    rw [← dot_sub,C.delay_sub D β z _ n (fun k hk => hm k (by omega) z hz)]
    exact hm n (by omega) z hz

theorem delay_prescribe (hd : C.delay D n) (β : ℝ) (v : V d) (t : ℝ) :
    ∃ z ∈ C.noiseSpace D, dot C.H ((C.f D β)^[n] (v+z)) = t := by
  obtain ⟨hm,u,hu,hne⟩ := hd
  let c := (t-dot C.H ((C.f D β)^[n] v)) / dot C.H ((C.A D ^ n) u)
  have hz := (C.noiseSpace D).smul_mem c hu
  refine ⟨c • u,hz,?_⟩
  have he := congrArg (dot C.H) (C.delay_sub D β _ v n (fun k hk => hm k hk _ hz))
  rw [dot_sub,map_smul,dot_smul] at he
  unfold c at *
  rw [div_mul_cancel₀ _ hne] at he
  linarith

theorem prescribe (hd : C.delay D n) (β M : ℝ) (w : List Bool) (x : V d) :
    ∃ y, C.arrivals D β (n+1) x y ∧ C.signs D β M w y := by
  induction w generalizing x with
  | nil => exact ⟨_,C.arrivals_zero D β (n+1) x,trivial⟩
  | cons a w ih =>
    obtain ⟨z,hz,he⟩ := delay_prescribe hd β (C.f D β x) (if a then β+M else β-M)
    obtain ⟨y,hy,hs⟩ := ih (C.f D β x + z)
    obtain ⟨v,hv,u,hu,rfl⟩ := arrivals_pred hy
    refine ⟨v,⟨z,hz,hv⟩,?_,u,hu,hs⟩
    rw [side,arrivals_obs hv hd.1,he]
    cases a <;> simp

end Cut
end Whittle
