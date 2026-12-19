module
public import FullPaperCoupledDataCanonicalReading
public import FullPaperFullEnergyObservedPotentialTransport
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
theorem coupledExteriorDataOfNative_fixed_window_potentials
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
      (W V : Opens (Space (m+1))) (hVW : (V : Set (Space (m+1)))⊆W)
      (H : Space (m+1)×Space (m+1)→ℝ),
      (∀ u z,restrictCLM Ω.isOpen.measurableSet
        (subset_univ (Ω : Set (Space (m+1)))) (G (u,z))=u.val) →
      (∀ u z,(fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
        =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))))]
        fun x => K (exteriorInnerTrace (toSourceDomain D) Ω S u) x+z.val x) →
      (∀ f : SmoothTest W,tsupport f.toFun⊆V →
        let F := nativeCompactTestSource (W : Set (Space (m+1))) (globalizeNativeTest f);
        ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
          v=ᵐ[domainMeasure V] (wkpBaseCoordinateCLM
            (exteriorFullWindowPotential Ω W S C hCoercive M.toSubmodule L G F)
            : Space (m+1)→ℝ) ∧
          ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure W) ∧
            (∫ y,H (x,y)*f y ∂domainMeasure W)=v x) →
      let d := coupledExteriorDataOfNative D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive;
      let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM;
      let R := coupledGlobalJetReadout e G;
      let hR := coupledGlobalJetReadout_isHkJet e G;
        IsCanonicalCoupledH1Reading D p γ a B Ω S g d V R hR ∧
        ∀ f : SmoothTest W,tsupport f.toFun⊆V →
          ∃ (ell : StrongDual ℝ
              (d.exteriorSpace.toSubmodule×weightedGradientSpace D.carrier p γ a))
            (v : Space (m+1)→ℝ),
            (∀ test,Integrable (fun x => f x*hkBase ⟨R test,hR test⟩ x)
              (domainMeasure W) ∧
              ell test=∫ x,f x*hkBase ⟨R test,hR test⟩ x ∂domainMeasure W) ∧
            ContDiffOn ℝ ∞ v (V : Set (Space (m+1))) ∧
            v=ᵐ[domainMeasure V] hkBase ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩ ∧
            ∀ x∈V,Integrable (fun y => H (x,y)*f y) (domainMeasure W) ∧
              (∫ y,H (x,y)*f y ∂domainMeasure W)=v x := by
  letI := A
  letI : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  dsimp only
  intro G W V hVW H hExterior hField hPot
  let e := nativeWeightedPairJetEquiv (p := p) D γ a Ω A S M hM
  let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω S)
  have hRead := coupledExteriorDataOfNative_canonical_reading
    D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive G V hExterior hField
  have hPoint := transported_fullEnergyPairSource_compact_potentials
    (X := partialDirichletH1 Ω S)
    (Y := Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (Ftype := ((exteriorJetSpace Ω A S).toSubmodule×weightedGradientSpace D.carrier p γ a))
    (exteriorMatrixForm Ω S C) M.toSubmodule L hCoercive e G W V hVW H (by
      intro f hf
      obtain ⟨v,hv,hAE,hInt⟩ := hPot f hf
      refine ⟨v,hv,?_,hInt⟩
      exact hAE)
  refine ⟨?_,?_⟩
  · exact hRead
  · exact hPoint
end PalomarPaper
