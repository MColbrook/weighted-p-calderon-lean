module
public import ActualUncutMatrixNormalDriftDNClassicalSymbol
public import ActualCompactMatrixNormalDriftPoissonComponent
public import ActualSchwartzPhysicalConormal
public import ActualCanonicalMatrixNormalDriftPlaneResponse

/-! SOURCE-CONSTRUCTED ALL-frequency physical comparison DN symbol. Actual
uncut compact-plane Poisson witnesses are constructed ONCE before all compact
output sets and all Schwartz data. The genuine transported solve is used only
to prove the full homogeneous expansion of that same uncut response. There is
no supplied Poisson, trace, remainder or symbol certificate. Codex AI
Codex AI; attributed native solve/transport and pinned
OpenAICalderon classical angular criterion reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_actual_uncut_matrix_normal_drift_DN_classical_symbol
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (χ : ContDiffBump (0:X n))
    (ζ : 𝓓((⊤ : TopologicalSpace.Opens (X n)),ℂ))
    (hζ : tsupport ζ.toFun⊆{y | signedLayerCoordinates (y,(0:ℝ))∈E.source})
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ.toFun ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' E.source)
    (hχsmall : χ.rOut<(1/2:ℝ)) :
    let B := actualNormalDriftParametricLayerCoefficients E.open_source
      (pullbackMetric (matrixPrincipalMetric A) E) hG
      (matrixChartFirstCoefficient A E)
      (matrixChartFirstCoefficient_contDiffOn A hA E hE hEi hG)
    let a := frequencyCutoffAmplitude χ ζ.toFun
    let τ := physicalSimplePlaneLift E (fun q : X n × X n => ζ.toFun q.2) η 1
    ∃ (α : ℝ)
      (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (Wr : PhysicalPoissonComponent D A hA hUE E τ Complex.reCLM)
      (Wi : PhysicalPoissonComponent D A hA hUE E τ Complex.imCLM),
      ∀ (Y : Set (X n)),IsCompact Y →
        (∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈E.source) →
        let s := physicalCanonicalDNPlaneSymbol D A E Wr.solution Wi.solution
        let b (k : ℕ) (y ν : X n) :=
          physicalMatrixTraceCoefficient E A B a k (ν,y)
        ∃ H : CompactClassicalAngularSymbol
          {y | signedLayerCoordinates (y,(0:ℝ))∈E.source} Y 1 s,
          H.coefficient=homogeneousAngularCoefficient b := by
  dsimp only
  obtain ⟨α,hUE,hPoint⟩ := exists_actual_smoothMatrix_shared_ellipticity D A hA
  let τ := physicalSimplePlaneLift E (fun q : X n × X n => ζ.toFun q.2) η 1
  obtain ⟨hτ,hK,hSupport⟩ := physicalSimplePlaneLift_joint_smooth_and_support E hEi.contDiffOn
    (fun q : X n × X n => ζ.toFun q.2) (ζ.contDiff.comp contDiff_snd)
      ζ.hasCompactSupport (fun ν y hy => show ζ.toFun y=0 from image_eq_zero_of_notMem_tsupport hy)
        η hTube 1
  let K := E '' (signedLayerCoordinates '' (tsupport ζ.toFun ×ˢ Icc (-η.rOut) η.rOut))
  have hSupp : ∀ ν x,x∉K → τ (ν,x)=0 := by
    intro ν x hx
    exact image_eq_zero_of_notMem_tsupport (f := fun z => τ (ν,z)) (fun hm => hx (hSupport ν hm))
  obtain ⟨Wr⟩ := exists_actual_compact_matrix_normal_drift_poisson_component
    D A hA hUE hPoint E hE hEi hSide hG hN τ hτ K hK hSupp Complex.reCLM
  obtain ⟨Wi⟩ := exists_actual_compact_matrix_normal_drift_poisson_component
    D A hA hUE hPoint E hE hEi hSide hG hN τ hτ K hK hSupp Complex.imCLM
  obtain ⟨ha,hK₀,hK₀U,ha0,hProj⟩ := frequencyCutoffAmplitude_actual_support E.source χ ζ hζ
  obtain ⟨β,hUE0,Zr,Zi,_⟩ := exists_actual_canonical_matrix_normal_drift_plane_response
    D A hA E hE hEi hSide hG hN hK₀ hK₀U (frequencyCutoffAmplitude χ ζ.toFun)
      ha.contDiffOn ha0 ζ.hasCompactSupport hProj η hTube
  refine ⟨α,hUE,Wr,Wi,?_⟩
  intro Y hY hYFace
  exact actual_uncut_matrix_normal_drift_DN_classical_symbol
    D A hA E hE hEi hSide hG hN χ ζ hζ η hTube hχsmall hY hYFace
      hUE0 (2*((0+1)+(0+1)+(n+1)+1)+1) Zr Zi hUE Wr Wi

end WeightedCalderon.GreenSource
