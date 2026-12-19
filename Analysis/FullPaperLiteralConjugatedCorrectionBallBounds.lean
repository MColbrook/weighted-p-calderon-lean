module
public import production_contract_full.LiteralCorrectionStatements
public import ActualLiteralConjugatedCorrectionBallBehavior
/-! Exact ordinary literal-map surface of the separately reviewed
native norm theorem. No source, inverse or state is reselected.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem literal_conjugated_correction_ball_bounds :
    LiteralConjugatedCorrectionBallBounds := by
  intro X Y W _ _ _ _ _ _ _ h d Cr Cs Cm Ce L delta rho F0
    hh hCr hCs hCm hCe hL hRho hF0 R S M E N f
    hR hS hM hE hf hN0 hN hDomain hData hContract
  exact WeightedCalderon.Nonlinear.actual_literal_conjugated_correction_ball_behavior
    h d Cr Cs Cm Ce L delta rho F0 hh hCr hCs hCm hCe hL hRho hF0
    R S M E N f hR hS hM hE hf hN0 hN hDomain hData hContract

end PalomarPaper
end
