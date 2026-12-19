module
public import FullPaperCoupledDataFullCompactSources
public import ActualSuperquadraticStoredWindowLocalMatrixSource
public import ActualSuperquadraticWindowWeightedGradient
public import FullPaperEnlargedFullPairSourceReadout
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
variable {m : ℕ} {p : ℝ} [Fact (0 < m+1)] [NeZero (m+1)] [Fact (1≤ENNReal.ofReal p)]

theorem superquadratic_coupled_full_compact_green_sources
    (D Dhat : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (Ω : Opens (Space (m+1)))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))))
    (g : MatrixField (m+1))
    (hΓ : frontier (D.carrier : Set (Space (m+1)))⊆frontier (Ω : Set (Space (m+1))))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (Ω : Set (Space (m+1)))=(Dhat.carrier : Set (Space (m+1)))\closure (D.carrier : Set (Space (m+1))))
    (C : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (Ω : Set (Space (m+1))))
    (hC : ∀ i j,(C i j : Space (m+1)→ℝ)=ᵐ[domainMeasure Ω]
      fun x => CalderonN.divergenceCoeff g x i j)
    (hSym : AESymmetricCoefficient C)
    (hCoercive : letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
      IsCoercive (exteriorMatrixForm Ω (frontier (Dhat.carrier : Set (Space (m+1)))) C))
    (hOuter : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (Ω : Set (Space (m+1))))
    (hM : (actualSuperquadraticInteriorSpace (toSourceDomain D) hp γ a hγ ha).toSubmodule=
      weightedGradientSpace D.carrier p γ a)
    (hK : IsWeightedBoundaryLift D p γ a B
      (boundaryLiftOfNative D (actualSuperquadraticBoundaryLift (toSourceDomain D) hp γ a hγ ha)))
    (T : Set (Space (m+1))) (hTDhat : T⊆Dhat.carrier)
    (gJ : MatrixField (m+1))
    (hMatch : ∀ x∈(D.carrier : Set (Space (m+1)))∩T,∀ i j,
      CalderonN.divergenceCoeff gJ x i j=LinearizedLocal.coefficient p γ a i j x)
    (hE : ∀ i j,(C i j : Space (m+1)→ℝ)=ᵐ[domainMeasure Ω]
      fun x => CalderonN.divergenceCoeff gJ x i j)
    (H : Space (m+1)×Space (m+1)→ℝ) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    (∀ K0 : Set (Space (m+1)),IsCompact K0 → K0⊆T →
      ∃ w : SuperquadraticCompactGreenWindow (toSourceDomain D) (toSourceDomain Dhat)
          Ω hp γ a hγ ha C hCoercive hOuter T gJ K0,
        ∀ f : SmoothTest Dhat.carrier,tsupport f.toFun⊆w.room →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
            v=ᵐ[domainMeasure w.room] (baseCoordCLM (w.source (nativeCompactTestSource
              (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈w.room,Integrable (fun y => H (x,y)*f y) (domainMeasure Dhat.carrier) ∧
              (∫ y,H (x,y)*f y ∂domainMeasure Dhat.carrier)=v x) →
    HasFullCoupledCompactGreenSources D Dhat p γ a B Ω
      (frontier (Dhat.carrier : Set (Space (m+1)))) g
      (coupledExteriorDataOfNative D p γ a B Ω A
        (frontier (Dhat.carrier : Set (Space (m+1)))) g hΓ
        (actualSuperquadraticInteriorSpace (toSourceDomain D) hp γ a hγ ha) hM
        (actualSuperquadraticBoundaryLift (toSourceDomain D) hp γ a hγ ha) hK
        C hC hSym hCoercive) T gJ H := by
  letI := A
  intro hWindow
  let Ds := toSourceDomain D
  let Dhs := toSourceDomain Dhat
  let M := actualSuperquadraticInteriorSpace Ds hp γ a hγ ha
  let K := actualSuperquadraticBoundaryLift Ds hp γ a hγ ha
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  apply coupledExteriorDataOfNative_full_compact_sources
    D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive Dhat T hTDhat gJ H
  intro K0 hK0 hKT
  obtain ⟨w,hPoint⟩ := hWindow K0 hK0 hKT
  refine ⟨w.room,?_,?_,w.gluing,w.exterior,?_,?_,?_⟩
  · intro x hx
    exact w.covers (hx.elim Or.inr Or.inl)
  · exact w.nativeWindow.room_inside.trans w.sourceInside
  · intro u z
    have hField := SuperquadraticCompactGreenWindow.weighted_gradient
      Ds Dhs Ω hp γ a hγ ha C hCoercive hOuter T gJ K0 w u z
    exact ae_restrict_of_ae_restrict_of_subset (by
      intro x hx
      exact ⟨hx.1,w.nativeWindow.room_inside hx.2⟩) hField
  · intro F hF
    have hFW : ∀ᵐ x ∂domainMeasure Dhat.carrier,x∉w.room → F x=0 := by
      filter_upwards [hF] with x hx hxW
      exact hx (fun hxK => hxW (w.covers (Or.inr hxK)))
    exact SuperquadraticCompactGreenWindow.local_matrix_source Ds Dhs Ω hp γ a hγ ha C hCoercive hOuter T gJ K0
      w hΓ hClosure hExterior
      (fun x hx i j => hMatch x ⟨hx.1,w.sourceInside (w.nativeWindow.room_inside hx.2)⟩ i j)
      hE F hFW
  · intro f hf
    obtain ⟨v,hv,hAE,hInt⟩ := hPoint f hf
    refine ⟨v,hv,?_,hInt⟩
    have hEq := exteriorEnlargedH10Source_coe
      Dhs Ω hOuter C hCoercive M.toSubmodule
      (K.comp (exteriorInnerTrace Ds Ω S)) w.gluing w.exterior
      (nativeCompactTestSource (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f))
    have hBase := congrArg wkpBaseCoordinateCLM hEq
    exact hAE.trans (.of_forall (fun x =>
      congrArg (fun t : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) => t x) hBase))
end PalomarPaper
