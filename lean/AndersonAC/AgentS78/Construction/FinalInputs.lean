-- This file was changed from its original, see THIRD_PARTY.md.
module
public import AndersonAC.S45.ConcentrationFinal
public import AndersonAC.GT.Interface
@[expose] public section


/-! Inputs to the construction. The clearing trial bound
(`clearingTrialZ_proof`) takes `ConcentrationInput` (Lemma 5.6), proved from
Golden–Thompson (`MuseGT.goldenThompson_proof`) and the trace helpers. -/

namespace AndersonAC.AgentS78

theorem concentrationInput_closed : AndersonAC.Blueprint.ConcentrationInput :=
  AndersonAC.AgentS45.concentrationInput_proof AndersonAC.MuseGT.goldenThompson_proof

end AndersonAC.AgentS78

