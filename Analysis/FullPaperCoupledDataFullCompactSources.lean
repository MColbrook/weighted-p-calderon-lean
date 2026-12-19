module
public import FullPaperCoupledDataCanonicalReading
public import FullPaperFullEnergyObservedPotentialTransport
public import FullPaperCoupledDataFixedWindowPotentials
public import FullPaperCoupledObservedH1Reading
public import FullPaperCoupledGlobalJetRoughLoad
public import FullPaperLocalMatrixNativeH1Reading
public import production_contract_full.FullCoupledGreenSourceVocabulary
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.ExteriorHilbert WeightedCalderon.DistributionRegularity
open scoped ENNReal InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
theorem coupledExteriorDataOfNative_full_compact_sources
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
    (hCoercive : letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A; IsCoercive (exteriorMatrixForm Ω S C))
    (Dhat : SmoothBoundedDomain (m+1)) (T : Set (Space (m+1)))
    (hTDhat : T⊆Dhat.carrier) (gJ : MatrixField (m+1))
    (H : Space (m+1)×Space (m+1)→ℝ) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe;
    let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S);
    (∀ K0 : Set (Space (m+1)),IsCompact K0 → K0⊆T →
      ∃ V : Opens (Space (m+1)),K0∪frontier (D.carrier : Set (Space (m+1)))⊆V ∧
        (V : Set (Space (m+1)))⊆T ∧
        ∃ G : (partialDirichletH1 Ω S×M.toSubmodule)→L[ℝ]
            HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))),
          (∀ u z,restrictCLM Ω.isOpen.measurableSet
            (subset_univ (Ω : Set (Space (m+1)))) (G (u,z))=u.val) ∧
          (∀ u z,(fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
            =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
            fun x => K (exteriorInnerTrace (toSourceDomain D) Ω S u) x+z.val x) ∧
          (∀ (F : Lp ℝ 2 (domainMeasure Dhat.carrier)),
            (∀ᵐ x ∂domainMeasure Dhat.carrier,x∉K0 → F x=0) →
            let P := G (exteriorFullWindowSource Ω Dhat.carrier S C hCoercive M.toSubmodule L G F);
            ∀ φ : SmoothTest V,
              Integrable (matrixPairDensity (metricConductivity gJ)
                (wkpGradientCLM P) (gradient φ.toFun)) (domainMeasure V) ∧
              Integrable (fun x => F x*φ x) (domainMeasure V) ∧
              (∫ x,matrixPairDensity (metricConductivity gJ)
                (wkpGradientCLM P) (gradient φ.toFun) x ∂domainMeasure V)=
                  ∫ x,F x*φ x ∂domainMeasure V) ∧
          (∀ f : SmoothTest Dhat.carrier,tsupport f.toFun⊆V →
            let F := nativeCompactTestSource (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f);
            ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
              v=ᵐ[domainMeasure V] (wkpBaseCoordinateCLM
                (exteriorFullWindowPotential Ω Dhat.carrier S C hCoercive M.toSubmodule L G F)
                : Space (m+1)→ℝ) ∧
              ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure Dhat.carrier) ∧
                (∫ y,H (x,y)*f y ∂domainMeasure Dhat.carrier)=v x)) →
      HasFullCoupledCompactGreenSources D Dhat p γ a B Ω S g
        (coupledExteriorDataOfNative D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive)
        T gJ H := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  dsimp only
  intro hWindow K0 hK0 hKT
  obtain ⟨V,hKV,hVT,G,hExterior,hField,hPDE,hPot⟩ := hWindow K0 hK0 hKT
  let d := coupledExteriorDataOfNative D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive
  let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM
  let R := coupledGlobalJetReadout e G
  let hR := coupledGlobalJetReadout_isHkJet e G
  have hFixed := coupledExteriorDataOfNative_fixed_window_potentials
    D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive
    G Dhat.carrier V (hVT.trans hTDhat) H hExterior hField hPot
  refine ⟨V,hKV,hVT,R,hR,hFixed.1,?_,hFixed.2⟩
  intro F hF
  obtain ⟨ell,hLoad⟩ := exists_coupled_global_jet_integral_load e G Dhat.carrier F
  have hNative := coupledExteriorDataOfNative_observed_H1_reading
    D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive
    G Dhat.carrier F ell (fun test => (hLoad test).2)
  have hLocal := local_matrix_equation_of_native_H1_reading
    ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩
    (G (exteriorFullWindowSource Ω Dhat.carrier S C hCoercive M.toSubmodule
      (K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)) G F))
    hNative V (metricConductivity gJ) F (hPDE F hF)
  refine ⟨ell,?_,hLocal⟩
  intro test
  exact ⟨(hLoad test).1,(hLoad test).2,
    (d.full_equation ell test).trans (hLoad test).2⟩
end PalomarPaper
