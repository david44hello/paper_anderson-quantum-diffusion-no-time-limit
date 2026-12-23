-- This file was changed from its original, see THIRD_PARTY.md.
module
public import AndersonAC.S78.Statements
public import AndersonAC.Blueprint.Interfaces
@[expose] public section


/-! The certificate package type with its construction input explicit.
`UniformCertificateInput` is required uniformly in dimension and admissible energy. -/
set_option autoImplicit false
noncomputable section

namespace AndersonAC.Blueprint.Packages

theorem certificates_of_uniform_input
    (hengine : ∀ e₂ : ℝ, e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100) →
      ∀ d : ℕ, 3 ≤ d → AndersonAC.S78.UniformCertificateInput d e₂) :
    (∀ {e₂ : ℝ}, e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100) → AndersonAC.Blueprint.WardInput → AndersonAC.Blueprint.BinaryInput → AndersonAC.Blueprint.InitializationInput e₂ → AndersonAC.Blueprint.ConcentrationInput → AndersonAC.Blueprint.DeletionInput → AndersonAC.Blueprint.ScatteringInput → AndersonAC.Blueprint.ResetInput → AndersonAC.Blueprint.CertificateFamily e₂) := by
  intro e₂ he _hw _hb _hi _hc _hd _hs _hr
  exact AndersonAC.S78.certificate_family_of_uniform_input e₂ (hengine e₂ he)

end AndersonAC.Blueprint.Packages

