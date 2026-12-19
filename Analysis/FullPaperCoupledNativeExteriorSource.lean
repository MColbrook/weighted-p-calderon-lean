module
public import FullPaperOriginalCollarJetEquivalence
public import FullPaperFullEnergyExteriorCoordinate
public import FullPaperWeightedLiftProjectedCostEquality
/-! The actual all-dual exterior covariance on the SAME pure full-pair sources.
No source equality is assumed; it follows from the common genuine boundary cost. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.GreenSource WeightedCalderon.ExteriorHilbert
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {p : ℝ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def coupledNativeExteriorSource
    (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Ω : Set (Space (m+1))))
    (hB : letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A; IsCoercive (exteriorMatrixForm Ω S C)) :
    StrongDual ℝ (exteriorJetSpace Ω A S).toSubmodule→L[ℝ]
      ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a) := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  let e := nativeWeightedPairJetEquiv D γ a Ω A S M hM
  let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)
  exact (transportedPairSource e
    (fullEnergyPairSource (X := partialDirichletH1 Ω S)
      (exteriorMatrixForm Ω S C) M.toSubmodule L hB)).comp exteriorDualInjection

theorem coupledNativeExteriorSource_coordinate
    (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Ω : Set (Space (m+1))))
    (hB : letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A; IsCoercive (exteriorMatrixForm Ω S C))
    (ell : StrongDual ℝ (exteriorJetSpace Ω A S).toSubmodule) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe;
    (coupledNativeExteriorSource D γ a Ω A S M hM K C hB ell).1=
      nativeExteriorJetEquiv Ω A S
        (coerciveExtendedSource (X := partialDirichletH1 Ω S)
          (exteriorMatrixForm Ω S C) M.toSubmodule
          (K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)) hB
          (ell.comp ((nativeExteriorJetEquiv Ω A S).toContinuousLinearEquiv.toContinuousLinearMap))).1 := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  exact fullEnergyPairSource_pure_exterior_coordinate D γ a Ω A S M hM K C hB ell

end PalomarPaper
