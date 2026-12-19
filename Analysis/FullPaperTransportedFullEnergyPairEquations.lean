module
public import FullPaperCoupledHilbertSourceTransport
/-! Exact full-energy inverse equations AFTER isometric transport.
The native pair space stays abstract during this proof. These are direct
proofs about the SAME fullEnergyPairSource; no inverse, equation, uniqueness
or compatibility certificate is an input. Codex AI.
Reuses the attributed full energy inverse and checked isometry transport. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y F : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem transported_fullEnergyPairSource_equation
    (B : X→L[ℝ]X→L[ℝ]ℝ) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ]Y) (hB : IsCoercive B)
    (e : (X×M)≃ₗᵢ[ℝ]F) :
    ∀ (ell : StrongDual ℝ F) (v : F),
      transportedPairForm e (coerciveExtendedForm B M L)
        (transportedPairSource e (fullEnergyPairSource B M L hB) ell) v=ell v := by
  exact transportedPairSource_equation e (coerciveExtendedForm B M L)
    (fullEnergyPairSource B M L hB)
    (fullEnergyPairSource_equation B M L hB)

theorem transported_fullEnergyPairSource_unique
    (B : X→L[ℝ]X→L[ℝ]ℝ) (M : Submodule ℝ Y) [CompleteSpace M]
    (L : X→L[ℝ]Y) (hB : IsCoercive B)
    (e : (X×M)≃ₗᵢ[ℝ]F) (ell : StrongDual ℝ F) (u : F)
    (hu : ∀ v,transportedPairForm e (coerciveExtendedForm B M L) u v=ell v) :
    u=transportedPairSource e (fullEnergyPairSource B M L hB) ell := by
  exact transportedPairSource_unique e (coerciveExtendedForm B M L)
    (fullEnergyPairSource B M L hB)
    (fullEnergyPairSource_unique B M L hB) ell u hu

end PalomarPaper
end
