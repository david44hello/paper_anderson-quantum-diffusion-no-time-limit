-- This file was changed from its original, see THIRD_PARTY.md.
module

public import AndersonAC.S9Inf.FiniteInfiniteComparison
public import AndersonAC.S9Shell.CubeShell

@[expose] public section

namespace AndersonAC.SolS9

theorem finite_infinite_resolvent_comparison_proof :
    AndersonAC.SolS9Inf.FiniteInfiniteComparisonStatement :=
  AndersonAC.SolS9Inf.finite_infinite_comparison_of_shell
    AndersonAC.SolS9Inf.latticeCubeShell_proof

end AndersonAC.SolS9
