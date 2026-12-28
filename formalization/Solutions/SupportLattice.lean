module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportLattice : Whittle.Support.Lattice.CoordinatesGoal ∧
  Whittle.Support.Lattice.InversionGoal ∧
  Whittle.Support.Lattice.MidpointGoal ∧
  Whittle.Support.Lattice.AddChangesGoal :=
  ⟨Whittle.Proofs.coordinates,
    Whittle.Proofs.inversion,
    Whittle.Proofs.midpoint,
    Whittle.Proofs.addChanges⟩

end Whittle.Proofs
