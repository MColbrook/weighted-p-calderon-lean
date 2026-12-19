module
public import PhysicalMatrixCanonicalSymbolRegularity
public import ActualCanonicalNormalDriftPhysicalFiniteExpansion
public import Proof.Manuscript.MovingTrace.CompactPowerSeriesTail
public import Proof.Manuscript.MovingTrace.ClassicalAngularAnnulus

/-! The true canonical DN plane symbol and its actual transport coefficients
are smooth in the genuine physical face coordinates. The underlying weak
solutions are the constructed canonical H1 states. The normalization identity
uses literal plane phases. Codex AI; actual trace chains
and the attributed pinned classical angular expansion calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer CalderonPaper
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem actual_canonical_normal_drift_physical_normalized_remainder_jets
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨi : ContDiff ℝ ∞ Ψ.symm)
    (hSide : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric Ψ.source (pullbackMetric (matrixPrincipalMetric A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (matrixPrincipalMetric A) Ψ) Ψ.source)
    (χ : ContDiffBump (0 : X n))
    (ζ : 𝓓((⊤ : TopologicalSpace.Opens (X n)),ℂ))
    (hζ : tsupport ζ.toFun⊆{y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source})
    (η : ContDiffBump (0:ℝ))
    (hTube : tsupport ζ.toFun ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
    (hχsmall : χ.rOut<(1/2:ℝ))
    {Y : Set (X n)} (hY : IsCompact Y)
    (hYFace : ∀ y∈Y,signedLayerCoordinates (y,(0:ℝ))∈Ψ.source)
    (R N : ℕ) :
    let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
      (matrixChartFirstCoefficient A Ψ)
      (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
    let a := frequencyCutoffAmplitude χ ζ.toFun
    let τ (M : ℕ) (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) M h
    ∀ {α0 : ℝ}
      (hUE0 : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α0)
      (M0 : ℕ)
      (Wr0 : PhysicalPoissonComponent D A hA hUE0 Ψ (τ M0 1) Complex.reCLM)
      (Wi0 : PhysicalPoissonComponent D A hA hUE0 Ψ (τ M0 1) Complex.imCLM),
      let s := physicalCanonicalDNPlaneSymbol D A Ψ Wr0.solution Wi0.solution
      let b (k : ℕ) (y ν : X n) :=
        physicalMatrixTraceCoefficient Ψ A B a k (ν,y)
      ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,0<h → h≤1 →
        ∀ ν∈unitAnnulus (X n),∀ y∈Y,∀ j≤N,
          ‖iteratedFDeriv ℝ j (fun q : X n × X n =>
            normalizedAnnulusRemainder s b R h q.2 q.1) (ν,y)‖≤C*h^R := by
  dsimp only
  intro α0 hUE0 M0 Wr0 Wi0
  let B := actualNormalDriftParametricLayerCoefficients Ψ.open_source
    (pullbackMetric (matrixPrincipalMetric A) Ψ) hG
    (matrixChartFirstCoefficient A Ψ)
    (matrixChartFirstCoefficient_contDiffOn A hA Ψ hΨ hΨi hG)
  let a := frequencyCutoffAmplitude χ ζ.toFun
  let b (k : ℕ) (y ν : X n) :=
    physicalMatrixTraceCoefficient Ψ A B a k (ν,y)
  let s := physicalCanonicalDNPlaneSymbol D A Ψ Wr0.solution Wi0.solution
  let M := (R+N)+2*((N+1)+(N+1)+(n+1)+1)+1
  obtain ⟨C1,hC1,hFinite⟩ := actual_canonical_normal_drift_physical_response_full_finite_expansion
    D A hA Ψ hΨ hΨi hSide hG hNorm χ ζ hζ η hTube
      unitAnnulus_isCompact (fun ν hν => hχsmall.trans_le hν.1)
      hY hYFace R N hUE0 M0 Wr0 Wi0
  obtain ⟨ha,hK₀,hK₀U,ha0,hProj⟩ := frequencyCutoffAmplitude_actual_support Ψ.source χ ζ hζ
  have hBase := actualMetricLayerBase_open Ψ.open_source
  have hJ : IsCompact (unitAnnulus (X n) ×ˢ Y) := unitAnnulus_isCompact.prod hY
  have hJU : (unitAnnulus (X n) ×ˢ Y)⊆actualMetricLayerBase Ψ.source :=
    fun q hq => ⟨unitAnnulus_ne_zero hq.1,hYFace q.2 hq.2⟩
  have hb (k : ℕ) : ContDiffOn ℝ ∞
      (physicalMatrixTraceCoefficient Ψ A B a k)
      (actualMetricLayerBase Ψ.source) :=
    physicalMatrixTraceCoefficient_contDiffOn Ψ hΨ hΨi A hA hG B
      hK₀ a ha.contDiffOn ha0 k
  obtain ⟨C2,hC2,hTail⟩ := compactPowerSeries_tail_jets hBase hJ hJU
    (physicalMatrixTraceCoefficient Ψ A B a) hb R (M+1) N
      (by dsimp only [M];omega)
  have hRead := physicalPairSolutionConormal_matrix_contDiffOn D A hA Ψ hΨ hΨi hSide hG hNorm
    hUE0 _ Wr0 Wi0
  refine ⟨C1+C2,add_nonneg hC1 hC2,?_⟩
  intro h hh hh1 ν hν y hy j hj
  let q : X n × X n := (ν,y)
  have hq : q∈actualMetricLayerBase Ψ.source := hJU ⟨hν,hy⟩
  let g := fun q : X n × X n => h • (physicalPlaneDephase h q*
    physicalPairSolutionConormal D A Ψ Wr0.solution Wi0.solution (h⁻¹ • q.1,q.2))
  let f := fun q : X n × X n => g q-∑ k∈Finset.range (M+1),(h:ℂ)^k*
    physicalMatrixTraceCoefficient Ψ A B a k q
  let t := fun q : X n × X n =>
    (∑ k∈Finset.range (M+1),(h:ℂ)^k*physicalMatrixTraceCoefficient Ψ A B a k q)-
      ∑ k∈Finset.range R,(h:ℂ)^k*physicalMatrixTraceCoefficient Ψ A B a k q
  have hg : ContDiffOn ℝ ∞ g (actualMetricLayerBase Ψ.source) :=
    ((physicalPlaneDephase_contDiff h).contDiffOn.mul
      (hRead.comp (((contDiff_const (c := h⁻¹)).smul contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun z hz => ⟨mem_univ _,hz.2⟩))).const_smul h
  have hSum (L : ℕ) : ContDiffAt ℝ ∞ (fun q => ∑ k∈Finset.range L,
      (h:ℂ)^k*physicalMatrixTraceCoefficient Ψ A B a k q) q :=
    ContDiffAt.sum (fun k _ => contDiffAt_const.mul ((hb k).contDiffAt (hBase.mem_nhds hq)))
  have hEq : (fun z : X n × X n => normalizedAnnulusRemainder s b R h z.2 z.1)=f+t := by
    funext z
    dsimp only [normalizedAnnulusRemainder,s,b,physicalCanonicalDNPlaneSymbol,f,t,g,Pi.add_apply]
    rw [←physicalPlaneDephase_scaled h z]
    simp only [Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [hEq,iteratedFDeriv_add_apply
    (((hg.contDiffAt (hBase.mem_nhds hq)).sub (hSum (M+1))).of_le (by simp))
    (((hSum (M+1)).sub (hSum R)).of_le (by simp))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f q‖+‖iteratedFDeriv ℝ j t q‖ := norm_add_le _ _
    _ ≤ C1*h^R+C2*h^R := add_le_add
      (hFinite h hh hh1 ν hν y hy j hj) (hTail h hh hh1 q ⟨hν,hy⟩ j hj)
    _ = (C1+C2)*h^R := by ring

end WeightedCalderon.GreenSource
