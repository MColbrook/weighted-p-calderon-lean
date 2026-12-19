module
public import PhysicalConormalChartTest

/-! Exact ALL-Schwartz association of the genuine physical comparison DN map
with its actual classical plane symbol. Native H1 reconstruction, actual
Gauss--Green, the true chart surface Jacobian and kernel-checked Fubini are
composed. No operator/quantization or conormal certificate is supplied.
The real input/output states and the 2*pi covector scaling remain explicit.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions Sobolev ENNReal SchwartzMap FourierTransform InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem actual_uncut_physical_DN_chart_quantization
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1))) (hEi : ContDiff ℝ ∞ E.symm)
    (ζ : X n → ℂ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (Wr : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.reCLM)
    (Wi : PhysicalPoissonComponent D A hA hUE E
      (physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1) Complex.imCLM)
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (j : Fin B.N) (hBj : ContDiff ℝ ∞ (B.chart j).symm)
    (hParam : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ∀ y : Space n,chartBoundaryParametrization (m := n) (Ω := D.carrier) j y=
        E (signedLayerCoordinates (y,(0:ℝ))))
    (ρ : X n → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρV : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      tsupport ρ⊆chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j)
    (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (hχ : tsupport χ.toFun⊆(B.chart j).source)
    (hχρ : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ∀ y∈chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j,
        χ.toFun (chartBoundaryParametrization (m := n) (Ω := D.carrier) j y)=ρ y)
    (H : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      CompactClassicalAngularSymbol
        (chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j)
        (tsupport (fun y => ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y))
        1 (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution)) :
    letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
    ∀ f : 𝓢(X n,ℂ),∃ Ur Ui : H¹((D.carrier : Set (Space (n+1)))),
      ((wkpBaseCoordinateCLM Ur : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).re) ∧
      ((wkpBaseCoordinateCLM Ui : Space (n+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (n+1) (D.carrier : Set (Space (n+1)))]
          fun x => (physicalCompactSchwartzBoundaryLift E ζ η f x).im) ∧
      ((matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
        (physicalFractionalTraceTwo D Ur)
        (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) : ℝ):ℂ)+
        Complex.I*(matrixPhysicalBoundaryForm D
          (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) hUE
          (physicalFractionalTraceTwo D Ui)
          (physicalFractionalTraceTwo D (compactBoundaryLift D χ)) : ℝ)=
        ∫ y : X n,((ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y:ℝ):ℂ)*
          physicalSymbolQuantization
            (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution) f y := by
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  let s := physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution
  let m := fun y => ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y
  let V := chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j
  have hV : IsOpen V := isOpen_chartBoundaryParameterDomain j
  obtain ⟨hm,hmc,hmρ⟩ := smooth_compact_localized_chartBoundaryJacobian j hBj ρ hρ hρc hρV
  have hmV : tsupport m⊆V := hmρ.trans hρV
  let Rr := fun ν => physicalSolutionConormalBoundaryPairing D A (Wr.solution ν) χ
  let Ri := fun ν => physicalSolutionConormalBoundaryPairing D A (Wi.solution ν) χ
  let F := fun ν y => (m y:ℂ)*physicalPairSolutionConormal D A E Wr.solution Wi.solution (ν,y)
  have hFI (ν : X n) : Integrable (F ν) := by
    convert localized_classical_symbol_plane_integrable hV m hm hmc hmV H ν using 1
    funext y
    dsimp only [F]
    rw [mul_assoc,physicalCanonicalDNPlaneSymbol_phase_identity]
  have hFr (ν : X n) (y : X n) : (F ν y).re=m y*
      physicalFamilyConormalTrace D A E
        (fun q : X n × X (n+1) => Wr.solution q.1 q.2) (ν,y) := by
    simp only [F,physicalPairSolutionConormal,physicalComplexCorrectionConormal,
      realImagPair,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_add,add_zero]
  have hFi (ν : X n) (y : X n) : (F ν y).im=m y*
      physicalFamilyConormalTrace D A E
        (fun q : X n × X (n+1) => Wi.solution q.1 q.2) (ν,y) := by
    simp only [F,physicalPairSolutionConormal,physicalComplexCorrectionConormal,
      realImagPair,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero]
  have hRr (ν : X n) : Rr ν=∫ y,(F ν y).re := by
    rw [show Rr ν=_ from physicalPoissonComponent_conormal_chart_test
      D A hA hUE E B j hParam _ _ Wr ν χ hχ ρ hρV hχρ]
    exact integral_congr_ae (.of_forall (fun y => (hFr ν y).symm))
  have hRi (ν : X n) : Ri ν=∫ y,(F ν y).im := by
    rw [show Ri ν=_ from physicalPoissonComponent_conormal_chart_test
      D A hA hUE E B j hParam _ _ Wi ν χ hχ ρ hρV hχρ]
    exact integral_congr_ae (.of_forall (fun y => (hFi ν y).symm))
  intro f
  obtain ⟨Ur,Ui,hUr,hUi,hRead⟩ :=
    actual_uncut_physical_DN_Schwartz_conormal_reconstruction
      D A hA hUE E hEi ζ hζ hζc η hTube Wr Wi f
  obtain ⟨hReadR,hReadI⟩ := hRead χ
  let Z := fun ξ : X n => ∫ y : X n,F ((2*Real.pi) • ξ) y*(𝓕 f) ξ
  have hZeq (ξ : X n) : Z ξ=∫ y : X n,
      (m y:ℂ)*Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_ℝ : ℂ))*
        s y ((2*Real.pi) • ξ)*(𝓕 f) ξ := by
    apply integral_congr_ae
    exact .of_forall (fun y => by
      dsimp only [F,s]
      rw [show ⟪ξ,(2*Real.pi) • y⟫_ℝ=
        ⟪(2*Real.pi) • ξ,y⟫_ℝ by simp only [inner_smul_left,inner_smul_right,conj_trivial],
        mul_assoc (m y:ℂ) (Complex.exp (Complex.I*(⟪(2*Real.pi) • ξ,y⟫_ℝ : ℂ)))
          (physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution y ((2*Real.pi) • ξ)),
        physicalCanonicalDNPlaneSymbol_phase_identity])
  have hJ := localized_classical_symbol_schwartz_joint_integrable hV m hm hmc hmV H f
  have hZI : Integrable Z :=
    hJ.integral_prod_right.congr (.of_forall (fun ξ => (hZeq ξ).symm))
  have hSwap : (∫ ξ : X n,Z ξ)=∫ y : X n,(m y:ℂ)*physicalSymbolQuantization s f y := by
    rw [integral_congr_ae (.of_forall hZeq)]
    exact localized_classical_symbol_schwartz_Fubini hV m hm hmc hmV H f
  have hReal :
      (∫ ξ : X n,complexRealWeight ((𝓕 f) ξ) (Rr ((2*Real.pi) • ξ)) (Ri ((2*Real.pi) • ξ)))=
        (∫ ξ : X n,Z ξ).re := by
    refine (integral_congr_ae ?_).trans (Complex.reCLM.integral_comp_comm hZI)
    exact .of_forall (fun ξ => by
      dsimp only
      rw [hRr,hRi]
      exact (complexRealWeight_integral_real_pair volume ((𝓕 f) ξ)
        (F ((2*Real.pi) • ξ)) (hFI _)).1)
  have hImag :
      (∫ ξ : X n,complexRealWeight ((𝓕 f) ξ) (Ri ((2*Real.pi) • ξ)) (-Rr ((2*Real.pi) • ξ)))=
        (∫ ξ : X n,Z ξ).im := by
    refine (integral_congr_ae ?_).trans (Complex.imCLM.integral_comp_comm hZI)
    exact .of_forall (fun ξ => by
      dsimp only
      rw [hRr,hRi]
      exact (complexRealWeight_integral_real_pair volume ((𝓕 f) ξ)
        (F ((2*Real.pi) • ξ)) (hFI _)).2)
  refine ⟨Ur,Ui,hUr,hUi,?_⟩
  change (_ : ℂ)+Complex.I*(_ : ℂ)=_
  rw [hReadR,hReadI]
  change ((∫ ξ : X n,complexRealWeight ((𝓕 f) ξ) (Rr ((2*Real.pi) • ξ))
    (Ri ((2*Real.pi) • ξ)):ℝ):ℂ)+Complex.I*
      ((∫ ξ : X n,complexRealWeight ((𝓕 f) ξ) (Ri ((2*Real.pi) • ξ))
        (-Rr ((2*Real.pi) • ξ)):ℝ):ℂ)=_
  rw [hReal,hImag,hSwap]
  apply Complex.ext <;> simp [m,s]

end WeightedCalderon.GreenSource
