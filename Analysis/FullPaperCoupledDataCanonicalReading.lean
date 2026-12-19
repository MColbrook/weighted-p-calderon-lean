module
public import FullPaperCoupledExteriorDataSourceBridge
public import FullPaperCoupledNativeCanonicalReading
public import production_contract_full.CanonicalCoupledGreenSourceVocabulary
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
theorem coupledExteriorDataOfNative_canonical_reading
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
    ∀ (G : (partialDirichletH1 Ω S×M.toSubmodule)→L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (V : Opens (Space (m+1))),
      (∀ u z,restrictCLM Ω.isOpen.measurableSet
        (subset_univ (Ω : Set (Space (m+1)))) (G (u,z))=u.val) →
      (∀ u z,(fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
        =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
        fun x => K (exteriorInnerTrace (toSourceDomain D) Ω S u) x+z.val x) →
      let d := coupledExteriorDataOfNative D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive;
      let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM;
      IsCanonicalCoupledH1Reading D p γ a B Ω S g d V
        (coupledGlobalJetReadout e G) (coupledGlobalJetReadout_isHkJet e G) := by
  letI := A
  intro G V hExterior hField
  dsimp only
  have h := coupled_native_pair_canonical_global_reading (p := p)
    D γ a Ω A S M hM K G V hExterior hField
  refine ⟨?_,?_,?_⟩
  · intro u
    change _=ᵐ[domainMeasure Ω] hkBase
      (outerJetReadout Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetSpace Ω A S)
        (exteriorJetSpace_isOuterJetModel Ω A S) u.1)
    rw [outerJetReadout_eq_actual Ω A S]
    exact (h.1 u).1
  · intro u
    change _=ᵐ[domainMeasure Ω] h1Gradient
      (outerJetReadout Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetSpace Ω A S)
        (exteriorJetSpace_isOuterJetModel Ω A S) u.1)
    rw [outerJetReadout_eq_actual Ω A S]
    exact (h.1 u).2
  · intro u
    change _=ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
      fun x => boundaryLiftOfNative D K (nativeInnerH12Trace D Ω A
        (outerJetReadout Ω S (nativeSurfaceH1Trace Ω A) (exteriorJetSpace Ω A S)
          (exteriorJetSpace_isOuterJetModel Ω A S) u.1)) x+u.2.val x
    rw [outerJetReadout_eq_actual Ω A S]
    exact h.2 u
end PalomarPaper
