module
public import FullPaperExteriorCoupledFormReadings
public import FullPaperCoupledHilbertSourceTransport
/-! Literal enlarged form under the SAME full-pair jet isometry.
The entire M and the actual native boundary lift remain unchanged. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.ExteriorHilbert
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {p : ℝ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem transported_coupled_form_literal_energy
    (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1))) (g : MatrixField (m+1))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Ω : Set (Space (m+1))))
    (hC : ∀ i j,(C i j : Space (m+1)→ℝ)=ᵐ[domainMeasure Ω]
      fun x => CalderonN.divergenceCoeff g x i j)
    (u v : (exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    let e := nativeWeightedPairJetEquiv D γ a Ω A S M hM;
    let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S);
    Integrable (matrixPairDensity (metricConductivity g)
      (h1Gradient (exteriorJetReadout Ω A S u.1))
      (h1Gradient (exteriorJetReadout Ω A S v.1))) (domainMeasure Ω) ∧
    transportedPairForm e
      (coerciveExtendedForm (X := partialDirichletH1 Ω S)
        (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier))
        (exteriorMatrixForm Ω S C) M.toSubmodule L) u v=
      coupledExteriorForm D p γ a Ω g (nativeInnerH12Trace D Ω A)
        (boundaryLiftOfNative D K) (exteriorJetReadout Ω A S u.1) u.2
          (exteriorJetReadout Ω A S v.1) v.2 := by
  letI := A
  dsimp only
  have hEnergy := exterior_matrix_form_eq_pure_jet_energy Ω A S g C hC u.1 v.1
  refine ⟨hEnergy.1,?_⟩
  rw [transportedPairForm_apply,coerciveExtendedForm_apply]
  change exteriorMatrixForm Ω S C ((nativeExteriorJetEquiv Ω A S).symm u.1)
    ((nativeExteriorJetEquiv Ω A S).symm v.1)+
    ⟪K (exteriorInnerTrace (toSourceDomain D) Ω S
        ((nativeExteriorJetEquiv Ω A S).symm u.1))+u.2.val,
      K (exteriorInnerTrace (toSourceDomain D) Ω S
        ((nativeExteriorJetEquiv Ω A S).symm v.1))+v.2.val⟫_ℝ=_
  rw [hEnergy.2]
  unfold coupledExteriorForm
  rw [boundaryLift_nativeInner_jetReadout,boundaryLift_nativeInner_jetReadout]
end PalomarPaper
