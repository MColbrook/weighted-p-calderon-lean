module
public import FullPaperCoupledDataFullCompactSources
public import ActualSuperquadraticStoredWindowLocalMatrixSource
public import ActualSuperquadraticWindowWeightedGradient
public import ActualSingularFullSourceLocalMatrixEquation
public import ActualSingularFullPhysicalSourceConclusions
public import CompactSmoothMetricExtension
public import ActualExteriorAccessibleBoundaryJoined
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

theorem singular_coupled_full_compact_green_sources
    (D Dhat : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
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

    (hM : (actualSingularInteriorSpace (toSourceDomain D) hp γ a hγ ha).toSubmodule=
      weightedGradientSpace D.carrier p γ a)
    (hK : IsWeightedBoundaryLift D p γ a B
      (boundaryLiftOfNative D (actualSingularBoundaryLift (toSourceDomain D) hp hp2 γ a hγ ha hne)))
    (T : Set (Space (m+1))) (hT : IsOpen T)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆T)
    (hTDhat : T⊆Dhat.carrier)
    (hTA : T⊆WeightedCalderon.Accessibility.exteriorAccessible D.carrier a)
    (gJ : MatrixField (m+1)) (hgJ : CalderonN.SmoothMetric T gJ)
    (hMatch : ∀ x∈(D.carrier : Set (Space (m+1)))∩T,∀ i j,
      CalderonN.divergenceCoeff gJ x i j=LinearizedLocal.coefficient p γ a i j x)
    (hE : ∀ i j,(C i j : Space (m+1)→ℝ)=ᵐ[domainMeasure Ω]
      fun x => CalderonN.divergenceCoeff gJ x i j)
    (H : Space (m+1)×Space (m+1)→ℝ) :
    letI : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (Ω : Set (Space (m+1))) := A;
    let M := actualSingularInteriorSpace (toSourceDomain D) hp γ a hγ ha;
    let K := actualSingularBoundaryLift (toSourceDomain D) hp hp2 γ a hγ ha hne;
    let L := K.comp (exteriorInnerTrace (toSourceDomain D) Ω (frontier (Dhat.carrier : Set (Space (m+1)))));
    ∀ (G : (partialDirichletH1 Ω (frontier (Dhat.carrier : Set (Space (m+1))))×M.toSubmodule)→L[ℝ]
        HkSpaceOn (m+1) 1 (univ : Set (Space (m+1))))
      (he : ∀ u z,restrictCLM Ω.isOpen.measurableSet
        (subset_univ (Ω : Set (Space (m+1)))) (G (u,z))=u.val),
      (∀ u z,(fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (G (u,z)) x))
        =ᵐ[domainMeasure D.carrier]
          fun x => K (exteriorInnerTrace (toSourceDomain D) Ω
            (frontier (Dhat.carrier : Set (Space (m+1)))) u) x+z.val x) →
      let Q := exteriorEnlargedH10Source (toSourceDomain Dhat) Ω hOuter C hCoercive
        M.toSubmodule L G he;
      ActualSingularFullPhysicalSourceConclusions (toSourceDomain D) (toSourceDomain Dhat)
        Ω p γ a C Q →
      (∀ K0 : Set (Space (m+1)),IsCompact K0 → K0⊆T →
        ∃ N : Opens (Space (m+1)),K0⊆N ∧ (N : Set (Space (m+1)))⊆T ∧
          ∀ f : SmoothTest Dhat.carrier,tsupport f.toFun⊆N →
            ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
              v=ᵐ[domainMeasure N] (baseCoordCLM (Q (nativeCompactTestSource
                (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
              ∀ x∈N,Integrable (fun y => H (x,y)*f y) (domainMeasure Dhat.carrier) ∧
                (∫ y,H (x,y)*f y ∂domainMeasure Dhat.carrier)=v x) →
      HasFullCoupledCompactGreenSources D Dhat p γ a B Ω
        (frontier (Dhat.carrier : Set (Space (m+1)))) g
        (coupledExteriorDataOfNative D p γ a B Ω A
          (frontier (Dhat.carrier : Set (Space (m+1)))) g hΓ M hM K hK
          C hC hSym hCoercive) T gJ H := by
  letI := A
  dsimp only
  intro G he hField hFull hPoint
  let Ds := toSourceDomain D
  let Dhs := toSourceDomain Dhat
  let M := actualSingularInteriorSpace Ds hp γ a hγ ha
  let K := actualSingularBoundaryLift Ds hp hp2 γ a hγ ha hne
  let S := frontier (Dhat.carrier : Set (Space (m+1)))
  let L := K.comp (exteriorInnerTrace Ds Ω S)
  let Q := exteriorEnlargedH10Source Dhs Ω hOuter C hCoercive M.toSubmodule L G he
  have hGlobal := fun F Φ hCrit hEnergy => (hFull.2 F Φ hCrit hEnergy).2.2.2
  apply coupledExteriorDataOfNative_full_compact_sources
    D p γ a B Ω A S g hΓ M hM K hK C hC hSym hCoercive Dhat T hTDhat gJ H
  intro K0 hK0 hKT
  have hΓc : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hKT' : K0∪frontier (D.carrier : Set (Space (m+1)))⊆T :=
    union_subset hKT hΓT
  obtain ⟨N,hKN,hNT,hPot⟩ := hPoint
    (K0∪frontier (D.carrier : Set (Space (m+1)))) (hK0.union hΓc) hKT'
  obtain ⟨Kc,hKc,hKKc,hKcN⟩ := exists_compact_between (hK0.union hΓc) N.isOpen hKN
  let V : Opens (Space (m+1)) := ⟨interior Kc,isOpen_interior⟩
  have hVKc : closure (V : Set (Space (m+1)))⊆Kc :=
    hKc.isClosed.closure_subset_iff.mpr interior_subset
  have hVc : IsCompact (closure (V : Set (Space (m+1)))) :=
    hKc.of_isClosed_subset isClosed_closure hVKc
  have hVN : (V : Set (Space (m+1)))⊆N := interior_subset.trans hKcN
  have hVclT : closure (V : Set (Space (m+1)))⊆T := hVKc.trans (hKcN.trans hNT)
  obtain ⟨U,gModel,hU,hVU,hUT,hgModel,hModel⟩ :=
    WeightedCalderon.ConductivityMetric.exists_global_smoothMetric_near_compact
      T hT gJ hgJ (closure (V : Set (Space (m+1)))) hVc hVclT
  obtain ⟨δ,hδ,Uband,hUband,hVUband,hFloor⟩ :=
    WeightedCalderon.Accessibility.exists_uniform_regular_band_neighborhood D.carrier a
      (closure (V : Set (Space (m+1)))) hVc
      (hVclT.trans (hTA.trans
        (WeightedCalderon.Accessibility.exteriorAccessible_subset_regularNeighborhood D.carrier a)))
  have hBand : ∀ x∈(D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))),δ≤‖a x‖ :=
    fun x hx => hFloor x ⟨hx.1,hVUband (subset_closure hx.2)⟩
  refine ⟨V,hKKc,hVN.trans hNT,G,he,?_,?_,?_⟩
  · intro u z
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left (hField u z)
  · intro F hF
    have hMod : ∀ x∈V,CalderonN.divergenceCoeff gModel x=metricConductivity gJ x := by
      intro x hx
      change CalderonN.divergenceCoeff gModel x=CalderonN.divergenceCoeff gJ x
      exact congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => Real.sqrt A.det • A⁻¹)
        (hModel (hVU (subset_closure hx)))
    have hMat : ∀ x∈(D.carrier : Set (Space (m+1)))∩(V : Set (Space (m+1))),∀ i j,
        metricConductivity gJ x i j=LinearizedLocal.coefficient p γ a i j x := by
      intro x hx i j
      exact hMatch x ⟨hx.1,hVN.trans hNT hx.2⟩ i j
    have hExt : ∀ i j,∀ᵐ x ∂domainMeasure Ω,x∈V → metricConductivity gJ x i j=C i j x := by
      intro i j
      filter_upwards [hE i j] with x hx _hxV
      exact hx.symm
    let P := G (exteriorFullWindowSource Ω Dhat.carrier S C hCoercive M.toSubmodule L G F)
    have hRead : restrictCLM Dhat.carrier.isOpen.measurableSet
        (subset_univ (Dhat.carrier : Set (Space (m+1)))) P=(Q F).val :=
      (exteriorEnlargedH10Source_coe Dhs Ω hOuter C hCoercive M.toSubmodule L G he F).symm
    exact actual_singular_full_source_local_matrix_equation
      Ds Dhs Ω hClosure hExterior hp hp2 γ a hγ ha C Q hGlobal
      V ((hVN.trans hNT).trans hTDhat) δ hδ hBand gModel hgModel
      (metricConductivity gJ) hMod hMat hExt F P hRead
  · intro f hf
    obtain ⟨v,hv,hAE,hInt⟩ := hPot f (hf.trans hVN)
    refine ⟨v,hv.mono hVN,?_,fun x hx => hInt x (hVN hx)⟩
    have hBase := congrArg wkpBaseCoordinateCLM
      (exteriorEnlargedH10Source_coe Dhs Ω hOuter C hCoercive
        M.toSubmodule L G he
        (nativeCompactTestSource (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f)))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVN hAE] with x hx
    exact hx.trans (congrArg
      (fun t : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) => t x) hBase)
end PalomarPaper
