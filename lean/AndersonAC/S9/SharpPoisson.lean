-- This file was changed from its original, see THIRD_PARTY.md.
module

public import AndersonAC.S9Fin.PoissonDomination
public import AndersonAC.S9.HelperStatements

@[expose] public section

/-! Sharp Poisson domination for finite-volume spectral measures, expressed as
the generic `BoundedPoissonMeasureInput`. -/

namespace AndersonAC.SolS9

theorem boundedPoisson_from_finite : BoundedPoissonMeasureInput :=
  finitePoissonDomination_proof

end AndersonAC.SolS9
