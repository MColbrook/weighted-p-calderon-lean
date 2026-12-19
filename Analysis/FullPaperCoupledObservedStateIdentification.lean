module
public import FullPaperCoupledExteriorDataSourceBridge
public import FullPaperFullEnergyObservedPotentialTransport
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior WeightedCalderon.ExteriorHilbert
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
theorem coupledExteriorDataOfNative_observed_state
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
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe;
    let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S);
    ∀ (G : (partialDirichletH1 Ω S×M.toSubmodule)→L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (W : Opens (Space (m+1))) (F : Lp ℝ 2 (domainMeasure W))
      (ell : StrongDual ℝ ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a)),
      let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM;
      (∀ test,ell test=∫ x,F x*hkBase
        ⟨coupledGlobalJetReadout e G test,coupledGlobalJetReadout_isHkJet e G test⟩ x
        ∂domainMeasure W) →
      (coupledExteriorDataOfNative D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive).fullSource ell=
        e (exteriorFullWindowSource Ω W S C hCoercive M.toSubmodule L G F) := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  dsimp only
  intro G W F ell hLoad
  let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM
  let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)
  have hObserved := transported_fullEnergyPairSource_observed_reading
    (X := partialDirichletH1 Ω S)
    (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (Ftype := ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a))
    (exteriorMatrixForm Ω S C) M.toSubmodule L hCoercive e G W F
  apply Eq.symm
  apply (coupledExteriorDataOfNative D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive).full_unique ell
  intro test
  exact (hObserved test).2.trans (hLoad test).symm
end PalomarPaper
