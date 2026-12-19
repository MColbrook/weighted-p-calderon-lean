module
public import PhysicalSchwartzKernelPairing
public import PhysicalSchwartzTraceIdentification
public import PhysicalBoundaryFormChartQuantization
public import PhysicalKernelDifferenceAlgebra
public import PhysicalSmoothingQuantizationAddition

/-! Actual common-input quantization of a physical kernel perturbation of
the genuine comparison DN form. The SAME native H1 states, fractional
traces and output test are used in both readings. The two real slots,
the surface density and the inverse2*pi covector dilation are explicit.
This auxiliary assembly's comparison witnesses are discharged by the
actual source-only classical factory. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace CalderonN CalderonPaper
open CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open scoped ContDiff Sobolev ENNReal SchwartzMap FourierTransform Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩
variable (D : SmoothBoundedDomain (n+1))
variable [B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1)))]

theorem exists_kernel_perturbed_physical_quantization
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (i : Fin B.N) (he : ContDiff ℝ ∞ (B.chart i))
    (hs : ContDiff ℝ ∞ (B.chart i).symm)
    (hSource : (B.chart i).source=E.target)
    (hParam : ∀ y : X n,(@chartBoundaryParametrization n (D.carrier : Set (Space (n+1))) B i y)=
      E (signedLayerCoordinates (y,(0:ℝ))))
    (hV : (@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i)=
      {y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (σ : X n → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσV : tsupport σ⊆(@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i))
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport (fun y => (σ y:ℂ)) ×ˢ Icc (-η.rOut) η.rOut⊆
      signedLayerCoordinates ⁻¹' E.source)
    (s : X n → X n → ℂ)
    (hComparison : PhysicalWeakDNChartQuantization D A hA hUE E
      (fun y => (σ y:ℂ)) η B i s)
    (hClass : ∀ Y : Set (X n),IsCompact Y →
      Y⊆(@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i) →
      Nonempty (CompactClassicalAngularSymbol
        ((@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i)) Y 1 s))
    (T : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2))
    (hSymT : ∀ F G,T F G=T G F)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hDifference : T-matrixPhysicalBoundaryForm D
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE=
        physicalSmoothKernelBoundaryForm D K hK hKc)
    (ρ0 : X n → ℝ) (hρ0 : ContDiff ℝ ∞ ρ0)
    (hρ0c : HasCompactSupport ρ0)
    (hρ0V : tsupport ρ0⊆(@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i)) :
    ∃ a : X n × X n → ℂ,OscillatoryKernel.IsSmoothingSymbol a ∧
      PhysicalFormLocalChartQuantization D T E (fun y => (σ y:ℂ)) η B i ρ0
        (fun y ν => s y ν+a (y,(2*Real.pi)⁻¹ • ν)) := by
  obtain ⟨κ,a,hκ,hκc,hκS,ha,hData⟩ :=
    exists_physical_schwartz_kernel_pairing D i he hs K hK hKc
      ρ0 σ hρ0 hρ0c hρ0V hσ hσc hσV
  let M := matrixPhysicalBoundaryForm D
    (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
  let P := physicalSmoothKernelBoundaryForm D K hK hKc
  have hAlg (F G : BoundaryData D 2) : T F G=M F G+P G F :=
    physical_form_kernel_difference_apply D T M hSymT
      (matrixPhysicalBoundaryForm_symmetric D _ hUE
        (smoothTensor_native_matrix_symmetric D A hA))
      K hK hKc hDifference F G
  have hFace : IsOpen ((@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i)) :=
    @isOpen_chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i
  refine ⟨a,ha,?_⟩
  unfold PhysicalFormLocalChartQuantization
  unfold PhysicalWeakDNChartQuantization at hComparison
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hOutput⟩ := hComparison f
  obtain ⟨φ,_hφ,hφS,hφFace,hKernelOutput⟩ := hData f
  have hζs : ContDiff ℝ ∞ (fun y => (σ y:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hσ
  have hζc : HasCompactSupport (fun y => (σ y:ℂ)) :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport σ) hσc _
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; rfl)
  obtain ⟨hEs,hEc⟩ := physicalCompactSchwartzBoundaryLift_smooth_compact
    E hEi (fun y => (σ y:ℂ)) hζs hζc η hTube f
  let φE : 𝓓((⊤ : Opens (X (n+1))),ℂ) :=
    ⟨physicalCompactSchwartzBoundaryLift E (fun y => (σ y:ℂ)) η f,
      hEs,hEc,subset_univ _⟩
  have hFront : EqOn φE.toFun φ.toFun
      (frontier (D.carrier : Set (Space (n+1)))) :=
    physical_schwartz_lift_eq_chart_lift_on_frontier
      D E hSide B i hSource hParam hV σ η f φ.toFun hφS hφFace
  have hTraceR := physical_fractionalTrace_eq_of_smooth_reading_and_frontier
    D φE φ Complex.reCLM Ur hUr hFront
  have hTraceI := physical_fractionalTrace_eq_of_smooth_reading_and_frontier
    D φE φ Complex.imCLM Ui hUi hFront
  have hFrequency := physicalSymbolQuantization_frequency_integrableOn
    hFace hClass f
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  intro ρ hρ hρc hρV hρone
  obtain ⟨χ,hχS,hχ,hQuantM⟩ := hOutput ρ hρ hρc hρV
  have hKernel := hKernelOutput ρ hρ hρc hρV hρone χ hχS hχ
  have hKernelSame := hKernel.2
  rw [←hTraceR,←hTraceI] at hKernelSame
  let Fr := physicalFractionalTraceTwo D Ur
  let Fi := physicalFractionalTraceTwo D Ui
  let G := physicalFractionalTraceTwo D (compactBoundaryLift D χ)
  let m (y : X n) := ρ y*(@chartBoundaryJacobian n (D.carrier : Set (Space (n+1))) B i y)
  obtain ⟨hm,hmc,hmρ⟩ :=
    smooth_compact_localized_chartBoundaryJacobian i hs ρ hρ hρc hρV
  obtain ⟨Hm⟩ := hClass (tsupport m) hmc (hmρ.trans hρV)
  have hJoint := localized_classical_symbol_schwartz_joint_integrable
    hFace m hm hmc (hmρ.trans hρV) Hm f
  have hIS : Integrable (fun y : X n =>
      (m y:ℂ)*physicalSymbolQuantization s f y) := by
    simpa only [physicalSymbolQuantization,←integral_const_mul,mul_assoc] using
      hJoint.integral_prod_left
  have hIA : Integrable (fun y : X n =>
      (m y:ℂ)*OscillatoryKernel.quantization a f y) := hKernel.1
  have hIntegral :
      (∫ y : X n,(m y:ℂ)*physicalSymbolQuantization s f y)+
        (∫ y : X n,(m y:ℂ)*OscillatoryKernel.quantization a f y)=
      ∫ y : X n,(m y:ℂ)*physicalSymbolQuantization
        (fun y ν => s y ν+a (y,(2*Real.pi)⁻¹ • ν)) f y := by
    rw [←integral_add hIS hIA]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y∈(@chartBoundaryParameterDomain n (D.carrier : Set (Space (n+1))) B i)
    · rw [physical_quantization_add_smoothing s a ha f y (hFrequency y hy),mul_add]
    · have hz : ρ y=0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => hy (hρV ht))
      simp [m,hz]
  have hMtyped :
      (((M Fr G:ℝ):ℂ)+Complex.I*(M Fi G:ℝ)) =
      ∫ y : X n,(m y:ℂ)*physicalSymbolQuantization s f y := by
    simpa only [M,Fr,Fi,G,m] using! hQuantM
  have hPtyped :
      (((P G Fr:ℝ):ℂ)+Complex.I*(P G Fi:ℝ)) =
      ∫ y : X n,(m y:ℂ)*OscillatoryKernel.quantization a f y := by
    simpa only [P,Fr,Fi,G,m] using! hKernelSame
  refine ⟨χ,hχS,hχ,?_⟩
  calc
    _ = (((M Fr G:ℝ):ℂ)+Complex.I*(M Fi G:ℝ))+
        (((P G Fr:ℝ):ℂ)+Complex.I*(P G Fi:ℝ)) := by
      change ((T Fr G:ℝ):ℂ)+Complex.I*(T Fi G:ℝ)=_
      have hR : T Fr G = M Fr G + P G Fr := hAlg Fr G
      have hI : T Fi G = M Fi G + P G Fi := hAlg Fi G
      have hPair := congrArg₂ (fun u v : ℝ => (u:ℂ)+Complex.I*(v:ℂ)) hR hI
      exact hPair.trans (by simp only [Complex.ofReal_add,mul_add]; abel)
    _ = (∫ y : X n,(m y:ℂ)*physicalSymbolQuantization s f y)+
        (∫ y : X n,(m y:ℂ)*OscillatoryKernel.quantization a f y) :=
      congrArg₂ (fun u v : ℂ => u+v) hMtyped hPtyped
    _ = _ := hIntegral

end WeightedCalderon.GreenSource
