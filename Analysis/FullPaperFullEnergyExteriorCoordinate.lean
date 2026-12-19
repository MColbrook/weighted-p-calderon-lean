module
public import FullPaperWeightedPairHilbertEquivalence
public import FullPaperCoupledHilbertSourceTransport
public import FullEnergyPairExteriorLoad
public import ExteriorInnerLifting
public import ExteriorPhysicalMatrixForm
/-! Exact exterior coordinate of the SAME full-pair inverse after the pure
jet isometry. No unrelated source operator is selected. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.ExteriorHilbert
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {p : ℝ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem fullEnergyPairSource_pure_exterior_coordinate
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
    let e := nativeWeightedPairJetEquiv D γ a Ω A S M hM;
    let eJ := nativeExteriorJetEquiv Ω A S;
    let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S);
    (e (fullEnergyPairSource (X := partialDirichletH1 Ω S)
      (exteriorMatrixForm Ω S C) M.toSubmodule L hB
      ((exteriorDualInjection ell).comp e.toContinuousLinearEquiv.toContinuousLinearMap))).1=
    eJ (coerciveExtendedSource (X := partialDirichletH1 Ω S)
      (exteriorMatrixForm Ω S C) M.toSubmodule L hB
      (ell.comp eJ.toContinuousLinearEquiv.toContinuousLinearMap)).1 := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  let e := nativeWeightedPairJetEquiv D γ a Ω A S M hM
  let eJ := nativeExteriorJetEquiv Ω A S
  let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)
  have hLoad : (exteriorDualInjection ell).comp e.toContinuousLinearEquiv.toContinuousLinearMap=
      (ell.comp eJ.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (ContinuousLinearMap.fst ℝ (partialDirichletH1 Ω S) M.toSubmodule) := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  dsimp only
  rw [hLoad,fullEnergyPairSource_exterior_load_eq]
  rfl
end PalomarPaper
