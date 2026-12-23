-- This file was changed from its original, see THIRD_PARTY.md.
module

public import AndersonAC.BoundaryFinite.BoundaryFinite

@[expose] public section

/-! Proof of the boundary package interface. -/

namespace AndersonAC.Blueprint.Packages

theorem boundary : BoundaryInput := AndersonAC.Boundary.boundary_proof_full

end AndersonAC.Blueprint.Packages
