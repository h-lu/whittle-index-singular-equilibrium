/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.InterpolatedError

/-! # Uniform summable inversion errors for all tests of linear growth -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice.Roots.Valid
open Grid
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}

theorem weighted (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) (hr : C.Rank D)
    (hp : R.density C D φ) :
    ∃ (ε A M : ℝ) (s : ℕ), 0 < ε ∧ 0 ≤ A ∧ 0 ≤ M ∧
      ∀ b m l, Feasible b m l →
        let x := C.X b m
        let u := C.U b m l
        let g := baseDensity C D R φ x u b.t
        b.t * size x u ≤ ε → Envelope g A ∧ ∀ z ∈ R.nodes C D b m l,
          |R.massAt C D b m l z / b.t^k - g z| * (1+‖z‖)^(k+2) ≤
            M*b.t^2 * size x u^s := by
  obtain ⟨ε,M,s,he,hM,hh⟩ := Proofs.inversion d D C hS h hr k R hR φ hp
  have hφ := hR.rapid hS h hp
  obtain ⟨P,hP,hp'⟩ := R.mass_bound C hS.1 (order k)
  obtain ⟨A,hA,ha⟩ := hR.base_envelope hS h hφ
  obtain ⟨B,hB,hb⟩ := second_envelope hφ
  refine ⟨min 1 ε,A,P+A+M*B+M,s,lt_min one_pos he,hA,by positivity,?_⟩
  intro b m l hf
  dsimp only
  intro ht
  let x := C.X b m
  let u := C.U b m l
  let g := baseDensity C D R φ x u b.t
  have h₁ := (le_min_iff.mp ht).1
  have hg : Envelope g A := ha x u _ b.t_pos h₁
  obtain ⟨a,haa,hae⟩ := hh b m l hf (le_min_iff.mp ht).2
  refine ⟨hg,fun z hz => ?_⟩
  have hi : |R.massAt C D b m l z / b.t^k - g z - b.t^2 * secondDensity φ a z| ≤
      M*b.t^3 * size x u^s := by
    simpa only [sub_sub,g,x,u,baseDensity,massAt] using hae z hz
  refine mass_interpolation (k := k) b.t_pos
    ((le_mul_of_one_le_right b.t_pos.le (size_one x u)).trans h₁)
    (one_le_pow₀ (by simp)) (one_le_pow₀ (size_one x u)) measureReal_nonneg hP hA
    (mul_nonneg hM.le hB) hM.le ?_ ?_ ?_ hi
  · rw [← pow_mul]
    exact hp' b m l hf _
  · rw [← pow_mul]
    exact hg.value _
  · rw [← pow_mul,mul_right_comm M]
    exact hb a _ haa z

end Support.Lattice.Roots.Valid
end Whittle
