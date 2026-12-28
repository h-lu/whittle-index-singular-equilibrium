/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.IntegratedRows

/-! # Uniform translation expansion of the actual unchanged subpopulation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β B R : ℝ} {i : Branch} {a : V d}
    {S : Roots d k} {φ : V k → ℝ}

theorem Support.Lattice.Roots.Valid.base_integral (hS : S.Valid C D) (H : BranchData C D ν i)
    (hφ : S.density C D φ) (ha : a ∈ tangent d)
    (hg : Test (shifted S (C.bias D ν β i) a) B) (x u : V d) (t : ℝ) :
    (∫ z, baseDensity C D S φ x u t z * shifted S (C.bias D ν β i) a z) =
      C.projectedSmooth D (C.bias D ν β i) a + t*keptTerm C D (C.bias D ν β i) x u a := by
  let g := shifted S (C.bias D ν β i) a
  have hp := hS.rapid H.1 H.2.1 hφ
  have h₂ := (hg.blend_int hp S C D 2 (x-u)).div_const 2
  have h₃ := (hg.blend_int hp S C D 3 C.p).div_const 6
  have he (z) : baseDensity C D S φ x u t z * g z =
      φ z*g z + t*(blend C D S φ 2 (x-u) z * g z / 2 - blend C D S φ 3 C.p z * g z / 6) := by
    rw [baseDensity,hS.first_rows H.1.1 hp]
    unfold blend
    ring
  unfold g at he
  simp_rw [he]
  have hi := (h₂.sub h₃).const_mul t
  simp only [Pi.sub_apply] at hi
  rw [integral_add (hg.int hp) hi,integral_const_mul,
    integral_sub h₂ h₃,integral_div,integral_div,hS.blend2 H hφ ha hg,hS.blend3 H hφ ha hg,
    ← hS.convolve H hφ ha,keptTerm,neg_div,sub_neg_eq_add]

theorem Support.BranchData.retained (H : BranchData C D ν i) (hR : 0 < R) :
    ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 ≤ M ∧ ∀ b : Budget, window C.q R b →
      ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let h := C.bias D ν (b.beta C.q) i
      b.t * size x u ≤ ε → ∀ a ∈ tangent d,
        |(∫ z, h (a+z) ∂partLaw C D b m l false) - C.projectedSmooth D h a -
          b.t*keptTerm C D h x u a| ≤ M*b.t^2*(1+‖a‖)*size x u^s := by
  obtain ⟨k,S,hS⟩ := choose_roots C D
  obtain ⟨_,_,_,hφ⟩ := hS.normal H.1 H.2.1
  obtain ⟨A,B,K,hA,hB,hK,hh⟩ := bias_ambient H hR
  obtain ⟨ε,M,s,he,hM,hm⟩ := hS.tested H.1 H.2.1 H.2.2.1 hφ
    (mul_nonneg hK (norm_nonneg S.writeMap))
  refine ⟨ε,M*shiftBound S A B,s,he,mul_nonneg hM (shiftBound_nonneg _ hA hB),?_⟩
  intro b hw m l hf
  dsimp only
  intro ht a ha
  let f := C.bias D ν (b.beta C.q) i
  obtain ⟨p,hp⟩ := hh _ hw
  have hg := hp.shape ha (shifted_cont S ha H _)
  have hu := hm b m l hf ht _ _ _ hg
  have hx : (∫ y, shifted S f a (S.coordinates y) ∂partLaw C D b m l false) =
      ∫ y, f (a+y) ∂partLaw C D b m l false := by
    apply integral_congr_ae
    filter_upwards [hS.support H.1 H.2.1 b m l] with y hy
    rw [shifted,Roots.write_apply,hy.1]
  unfold f at hx
  rw [hx,hS.base_integral H hφ ha hg.test] at hu
  rw [sub_sub]
  exact hu.trans_eq (by ring)

end Whittle
