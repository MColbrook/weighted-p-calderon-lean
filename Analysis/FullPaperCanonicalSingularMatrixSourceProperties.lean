module
public import FullPaperBoundedWeightedReadoutBridge
public import FullPaperCanonicalSuperquadraticKernelProperties
public import FullPaperSingularWeightedSourceSolutionBridge
public import WeightedGreenSourceTheorem
public import SingularMetricGreenIntegrability
/-! The SAME canonical singular H01 inverse and Green kernel satisfy the full
pure source, joint LF and entire-room Dirichlet comparison contracts.
No supplied state, kernel, source-law or regularity certificate is used. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace EllipticPdes
open WeightedCalderon.GreenSource WeightedCalderon.SingularSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
local instance : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

theorem canonical_singular_matrix_source_properties
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p) (hp2 : p < 2)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Gamma : Set (Space (m+1)))
    (haR : ContDiffOn ℝ ∞ a
      (boundaryJoinedRegular (D.carrier : Set (Space (m+1))) a Gamma)) :
    let R := boundaryJoinedRegularOpen D a ha Gamma
    let hRreg : (R : Set (Space (m+1))) ⊆
        (D.carrier : Set (Space (m+1))) ∩ {y | a y≠0} :=
      Accessibility.boundaryJoinedRegular_subset_regular D.carrier a Gamma
    let G := actualSingularGreenKernel (toSourceDomain D)
      hp hp2 gamma a hgamma ha R R.isOpen hRreg haR
    MatrixKernelProperties R (linearizedConductivity p gamma a) G
      (kernelDistribution R G) ∧
    HasSmallRoomDirichletComparison R (linearizedConductivity p gamma a) G ∧
    HasSingularGreenSource D p gamma a R G := by
  intro R hRreg G
  let Ds := toSourceDomain D
  have hRO : (R : Set (Space (m+1))) ⊆ D.carrier := hRreg.trans inter_subset_left
  have hGammaSmooth := smoothPositiveWeight_contDiffOn_regular Ds gamma hgamma
    (R : Set (Space (m+1))) hRO
  have hne : ∀ x∈(R : Set (Space (m+1))),a x≠0 := fun x hx => (hRreg hx).2
  have hProps : MatrixKernelProperties R (linearizedConductivity p gamma a) G
      (kernelDistribution R G) := by
    apply matrixKernelProperties_of_linearized_columns R p gamma a
      hGammaSmooth haR hne G
    · exact actualSingularGreenKernel_smooth Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR
    · exact actualSingularGreenKernel_locallyIntegrable_joint
        Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR
    · exact actualSingularGreenKernel_symmetric
        Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR
    · exact actualSingularGreenKernel_locallyIntegrable_columns
        Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR
    · intro y hy phi
      exact linearized_column_equation_restrict D.carrier R hRO p gamma a
        hGammaSmooth haR hne G y
        (actualSingularGreenKernel_point_source_columns
          Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR y hy) phi
  refine ⟨hProps,?_,?_⟩
  · intro W hW
    have hWR : (W : Set (Space (m+1))) ⊆ R := subset_closure.trans hW
    have hWO : (W : Set (Space (m+1))) ⊆ D.carrier := hWR.trans hRO
    obtain ⟨c,C,delta,N,hc,hC,hdelta,hN,hLo,hHi,haLo,haHi,H,hH,hOff⟩ :=
      actualSingularGreenKernel_comparison_on_every_regular_window
        Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR W hW
    let hGammaW := smoothPositiveWeight_contDiffOn_regular Ds gamma hgamma W hWO
    let GB := uniformGreenKernel W (D.bounded.subset hWO) p c C delta N
      hp hc hC hdelta hN gamma a hGammaW (haR.mono hWR) hLo hHi haLo haHi
    have hGB : IsDirichletMatrixKernel W (linearizedConductivity p gamma a) GB :=
      uniformGreenKernel_isDirichletMatrixKernel W hn (D.bounded.subset hWO)
        p c C delta N hp hc hC hdelta hN gamma a hGammaW
        (haR.mono hWR) hLo hHi haLo haHi
    refine ⟨GB,H,hGB,hH,hOff,?_⟩
    exact kernelDistribution_add_of_off_diagonal W G GB H
      (hProps.2.1.mono_set (fun z hz => ⟨hWR hz.1,hWR hz.2⟩))
      hGB.1.2.1 hH hOff
  · let Sn := actualSingularSource Ds hp hp2 gamma a hgamma ha
    let S := fun F => ofNativeH01 (Sn F)
    obtain ⟨hSolution,hUnique,_hSym,hPotential,_hLocal,hRows,_hRest⟩ :=
      singular_weighted_Green_source_theorem
        Ds hp hp2 gamma a hgamma ha R R.isOpen hRreg haR
    let b := SuperquadraticSource.actualContinuousSourceBounds Ds p gamma a hgamma ha
    refine ⟨S,?_,?_,?_⟩
    · simpa only [S] using! isBoundedHkMap_of_native_clm
        (D.carrier : Set (Space (m+1)))
        (actualSingularSourceH1 Ds hp hp2 gamma a hgamma ha)
    · intro F
      refine ⟨?_,?_⟩
      · apply (singularWeightedSourceSolution_iff_native D p hp hp2 gamma a
          b.weight_measurable b.field_measurable b.weight_nonneg F (S F)).mpr
        simpa only [S,toNative_ofNative_H01] using! hSolution F
      · intro U hU
        have hUN := (singularWeightedSourceSolution_iff_native D p hp hp2 gamma a
          b.weight_measurable b.field_measurable b.weight_nonneg F U).mp hU
        have hEq := hUnique F (toNativeH01 U) hUN
        simpa only [ofNative_toNative_H01,S] using!
          congrArg (fun W => ofNativeH01 W) hEq
    · intro K hK hKR F hF
      filter_upwards [hPotential K hK hKR F hF,hRows K hK hKR F hF] with x hx hi
      refine ⟨hi,?_⟩
      simpa only [S,h01Base_eq_native,toNative_ofNative_H01] using! hx.symm

end PalomarPaper
end
