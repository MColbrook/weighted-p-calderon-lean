module
public import production_contract_full.CoupledGreenSourceVocabulary
public import FullPaperTransportedCoupledLiteralForm
public import FullPaperTransportedFullEnergyPairEquations
public import FullPaperTransportedCoupledFormProperties
/-! Direct complete output record for the genuine enlarged full-pair form.
No native functional is applied to a native pair in the public header. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.ExteriorHilbert
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def coupledExteriorDataOfNative
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (hΓ : frontier (D.carrier : Set (Space (m+1)))⊆frontier (Ω : Set (Space (m+1))))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hK : IsWeightedBoundaryLift D p γ a B (boundaryLiftOfNative D K))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Ω : Set (Space (m+1))))
    (hC : ∀ i j,(C i j : Space (m+1)→ℝ)=ᵐ[domainMeasure Ω]
      fun x => CalderonN.divergenceCoeff g x i j)
    (hSym : AESymmetricCoefficient C)
    (hCoercive : letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A; IsCoercive (exteriorMatrixForm Ω S C)) :
    CoupledExteriorData D p γ a B Ω S g := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  let J := exteriorJetSpace Ω A S
  let hJ := exteriorJetSpace_isOuterJetModel Ω A S
  let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM
  let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)
  let b := transportedPairForm e
    (coerciveExtendedForm (X := partialDirichletH1 Ω S)
      (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier))
      (exteriorMatrixForm Ω S C) M.toSubmodule L)
  let Q := transportedPairSource e
    (fullEnergyPairSource (X := partialDirichletH1 Ω S)
      (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier))
      (exteriorMatrixForm Ω S C) M.toSubmodule L hCoercive)
  have hNativeSymmetry := exteriorMatrixForm_symmetric Ω S C hSym
  have hSymmetry := transported_coupled_form_symmetric (X := partialDirichletH1 Ω S) (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier)) (F := ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a)) (exteriorMatrixForm Ω S C) M.toSubmodule L e hNativeSymmetry
  have hBound := transported_coupled_form_coercive (X := partialDirichletH1 Ω S) (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier)) (F := ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a)) (exteriorMatrixForm Ω S C) M.toSubmodule L e hCoercive
  have hEquation := transported_fullEnergyPairSource_equation (X := partialDirichletH1 Ω S) (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier)) (F := ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a)) (exteriorMatrixForm Ω S C) M.toSubmodule L hCoercive e
  have hUnique := transported_fullEnergyPairSource_unique (X := partialDirichletH1 Ω S) (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier)) (F := ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a)) (exteriorMatrixForm Ω S C) M.toSubmodule L hCoercive e
  refine {
    trace := nativeSurfaceH1Trace Ω A
    innerTrace := nativeInnerH12Trace D Ω A
    exteriorSpace := J
    full_kernel := hJ
    lift := boundaryLiftOfNative D K
    form := b
    source := Q.comp exteriorDualInjection
    fullSource := Q
    full_property := ?_
    source_is_full := by intro ell; rfl
    full_equation := ?_
    full_unique := ?_ }
  · refine ⟨nativeSurfaceH1Trace_spec Ω A,nativeInnerH12Trace_spec D Ω A hΓ,hK,
      ?_,?_,?_,?_,?_⟩
    · intro u v
      have h := transported_coupled_form_literal_energy (p := p) D γ a Ω A S g M hM K C hC u v
      have hu := outerJetReadout_eq_actual Ω A S hJ u.1
      have hv := outerJetReadout_eq_actual Ω A S hJ v.1
      dsimp only [J]
      rw [hu,hv]
      exact h
    · exact hSymmetry
    · exact hBound
    · intro ell v
      exact hEquation (exteriorDualInjection ell) v
    · intro ell u hu
      exact hUnique (exteriorDualInjection ell) u hu
  · exact hEquation
  · exact hUnique
end PalomarPaper
