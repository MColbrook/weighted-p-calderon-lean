module
public import FullPaperCoupledHilbertSourceTransport
/-! Symmetry and coercivity after transporting the literal enlarged form.
The native product remains abstract; tests lie only in the pure target. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon.ExteriorHilbert
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y F : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem transported_coupled_form_symmetric
    (B : X→L[ℝ]StrongDual ℝ X) (M : Submodule ℝ Y) (L : X→L[ℝ]Y)
    (e : (X×M)≃ₗᵢ[ℝ]F) (hB : ∀ x w,B x w=B w x) :
    ∀ u v : F,transportedPairForm e (coerciveExtendedForm B M L) u v=
      transportedPairForm e (coerciveExtendedForm B M L) v u :=
  transportedPairForm_symmetric e (coerciveExtendedForm B M L)
    (coerciveExtendedForm_symmetric B M L hB)

theorem transported_coupled_form_coercive
    (B : X→L[ℝ]StrongDual ℝ X) (M : Submodule ℝ Y) (L : X→L[ℝ]Y)
    (e : (X×M)≃ₗᵢ[ℝ]F) (hB : IsCoercive B) :
    ∃ c : ℝ,0<c ∧ ∀ u : F,c*‖u‖^2≤transportedPairForm e
      (coerciveExtendedForm B M L) u u :=
  transportedPairForm_coercive e (coerciveExtendedForm B M L)
    (coerciveExtendedForm_coercive B M L hB)
end PalomarPaper
