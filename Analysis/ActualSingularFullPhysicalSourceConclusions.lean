module
public import ActualSingularFullMeasuredMetricGreen

/-! Literal full singular physical source conclusions, as an OUTPUT bundle.
The critical constraint, original weighted finite energy, and EVERY admissible
H01 test equation with all three integrabilities are retained verbatim from the
accepted full measured source theorem. No statement is replaced by a model
certificate. Codex AI; original full-form proofs
and actual spaces by Codex AI retain attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
variable {m : ℕ}

def ActualSingularFullPhysicalSourceConclusions
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (bE : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (Q : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))) : Prop :=
(∀ F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))),
          (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
            wkpGradientCLM (Q F).val x=0) ∧
          Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM (Q F).val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier)) ∧
        (∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
          (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))),
          (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
            wkpGradientCLM Φ.val x=0) →
          Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
          Integrable (fun x => ∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (wkpGradientCLM Φ.val x) i)
              (SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) ∧
          Integrable (fun x => ⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
              (WeightedCalderon.WeakProblem.domainMeasure D.carrier) ∧
          Integrable (fun x => F x*wkpBaseCoordinateCLM Φ.val x)
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
          (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
            (wkpGradientCLM Φ.val x) i
              ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) +
          (∫ x,⟪wkpGradientCLM (Q F).val x,
            fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ
              ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier) =
          ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
            ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))

end WeightedCalderon.PhysicalExterior
