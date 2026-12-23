-- This file was changed from its original, see THIRD_PARTY.md.
module

public import AndersonAC.Blueprint.Interfaces
public import AndersonAC.Spectral.SpectralProof
public import AndersonAC.Transport.Law
public import AndersonAC.Transport.Sign
public import AndersonAC.Transport.Spectral
public import AndersonAC.Bridge.Bridge
public import AndersonAC.S2.WardPackage
public import AndersonAC.BoundaryFinite.Package
public import AndersonAC.Prob.Binary
public import AndersonAC.S45.ConcentrationPackageProof
public import AndersonAC.S45.Deletion
public import AndersonAC.S6.Package
public import AndersonAC.S9.AveragingPackage
public import AndersonAC.S9.ReadoutPackage
public import AndersonAC.S78.Reset
public import AndersonAC.S9.PurityPackage
public import AndersonAC.S3.InitializationPackage
public import AndersonAC.S78.CertificatesPackage

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

/-! Assembly of the final theorem from the package theorems. Every package is proved;
`Audit.lean` prints the axioms of `anderson_challenge` and of each package. -/

namespace AndersonAC.Blueprint

theorem paperTheorem_blueprint : PaperTheorem := by
  obtain ⟨e₂, he, hi⟩ := Packages.initialization
  have hcert := Packages.certificates he Packages.ward Packages.binary hi
    Packages.concentration Packages.deletion Packages.scattering Packages.reset
  exact paperTheorem_of_packages he hcert Packages.spectral Packages.boundary
    Packages.averaging Packages.readout Packages.purity

theorem simonProblem_blueprint : SimonProblem :=
  simonProblem_of_paper paperTheorem_blueprint Packages.lawTransport
    Packages.signTransport Packages.spectralTransport

/-- The final target: Simon's Problem 1 in independent Mathlib-only form. -/
theorem anderson_challenge : AndersonChallenge.Statement :=
  Packages.challengeBridge simonProblem_blueprint

end AndersonAC.Blueprint
