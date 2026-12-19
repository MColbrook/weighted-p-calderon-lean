module
public import FullPaperCoupledGlobalJetWeightedReading
public import FullPaperCoupledGlobalJetExteriorReading
public import FullPaperExteriorCoupledFormReadings
/-! Value, weak gradient and literal interior weighted field of the SAME native
full-pair gluing after the genuine jet/weighted-space isometry. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem coupled_native_pair_canonical_global_reading
    (D : SmoothBoundedDomain (m+1)) (γ : Space (m+1)→ℝ)
    (a : Space (m+1)→Space (m+1)) (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (S : Set (Space (m+1)))
    (M : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM : M.toSubmodule=weightedGradientSpace D.carrier p γ a)
    (K : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier)) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    ∀ (G : (partialDirichletH1 Ω S×M.toSubmodule)→L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (V : Opens (Space (m+1))),
      (∀ u z,restrictCLM Ω.isOpen.measurableSet
        (subset_univ (Ω : Set (Space (m+1)))) (G (u,z))=u.val) →
      (∀ u z,(fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
        =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
        fun x => K (exteriorInnerTrace (toSourceDomain D) Ω S u) x+z.val x) →
      let e := nativeWeightedPairJetEquiv D γ a Ω A S M hM;
      (∀ u,
        hkBase ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩
          =ᵐ[domainMeasure Ω] hkBase (exteriorJetReadout Ω A S u.1) ∧
        h1Gradient ⟨coupledGlobalJetReadout e G u,coupledGlobalJetReadout_isHkJet e G u⟩
          =ᵐ[domainMeasure Ω] h1Gradient (exteriorJetReadout Ω A S u.1)) ∧
      ∀ u,(fun x => linearizedSqrtAction p (γ x) (a x)
        (h1Gradient ⟨coupledGlobalJetReadout e G u,
          coupledGlobalJetReadout_isHkJet e G u⟩ x))
        =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
        fun x => boundaryLiftOfNative D K
          (nativeInnerH12Trace D Ω A (exteriorJetReadout Ω A S u.1)) x+u.2.val x := by
  letI := A
  intro G V hExterior hField
  dsimp only
  let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM
  constructor
  · apply coupledGlobalJetReadout_exterior_reading e G Ω
      (fun u => exteriorJetReadout Ω A S u.1)
    intro u
    rw [hExterior (e.symm u).1 (e.symm u).2,toNativeHk_exteriorJetReadout]
    rfl
  · apply coupledGlobalJetReadout_weighted_reading e G p γ a
      ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))
    intro u
    have h := hField (e.symm u).1 (e.symm u).2
    rw [boundaryLift_nativeInner_jetReadout D Ω A S K u.1]
    exact h
end PalomarPaper
