module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportProjected : Whittle.Support.Lemma_7_2 ∧
  Whittle.Support.HoffmanGoal ∧
  Whittle.Support.FaceGoal ∧
  Whittle.Support.CurvatureGoal ∧
  Whittle.Support.Lemma_7_3 :=
  ⟨Whittle.Proofs.projected,
    Whittle.Proofs.hoffman,
    Whittle.Proofs.face,
    Whittle.Proofs.curvature,
    Whittle.Proofs.faceGrowth⟩

end Whittle.Proofs
