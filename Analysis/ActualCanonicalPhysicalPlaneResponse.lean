module
public import ActualComplexPoissonConormalCorrection

/-! Construction of ONE genuine canonical comparison-DN plane-response
family. True Dirichlet uniqueness identifies every transport order and
semiclassical scale with this same response at the scaled covector, including
all closure derivatives and the actual physical conormal on the entire face.
The unused compact sets in the initial solve only discard quantitative bounds;
the returned solutions and all identities still quantify over EVERY frequency.
Codex AI; actual weak uniqueness and physical solve reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩
local instance : Fact (0<n+1) := ⟨by omega⟩

def physicalPairSolutionConormal (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (ψr ψi : X n → 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ)) : X n × X n → ℂ :=
  physicalComplexCorrectionConormal D A Ψ (fun ν x => ψr ν x) (fun ν x => ψi ν x)

theorem exists_actual_canonical_physical_plane_response
    (D : SmoothBoundedDomain (n+1)) (hn : 2 < n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨi : ContDiff ℝ ∞ Ψ.symm)
    (hSide : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric Ψ.source (pullbackMetric (conductivityMetricField A) Ψ))
    (hNorm : HasNormalMetricBlock 0
      (pullbackMetric (conductivityMetricField A) Ψ) Ψ.source)
    {K₀ : Set (X n × X n)} (hK₀ : IsClosed K₀)
    (hK₀U : K₀⊆actualMetricLayerBase Ψ.source)
    (a : X n × X n → ℂ)
    (ha : ContDiffOn ℝ ∞ a (actualMetricLayerBase Ψ.source))
    (ha0 : ∀ q∉K₀,a q=0)
    {K : Set (X n)} (hK : IsCompact K) (hProj : ∀ q∈K₀,q.2∈K)
    (η : ContDiffBump (0 : ℝ))
    (hTube : K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' Ψ.source)
 :
    let B := actualMetricParametricLayerCoefficients Ψ.open_source
      (pullbackMetric (conductivityMetricField A) Ψ) hG
    let τ (M : ℕ) (h : ℝ) := physicalParametricLayerTrial B Ψ a η
      (ParametricLayerCoefficients.planePhase (fun ν : X n => ν)) M h
    ∃ (α : ℝ)
      (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
      (Wr : PhysicalPoissonComponent D A hA hUE Ψ (τ (2*((0+1)+(0+1)+(n+1)+1)+1) 1) Complex.reCLM)
      (Wi : PhysicalPoissonComponent D A hA hUE Ψ (τ (2*((0+1)+(0+1)+(n+1)+1)+1) 1) Complex.imCLM),
      ContDiffOn ℝ ∞ (physicalComplexCorrectionConormal D A Ψ Wr.correction Wi.correction)
        ((univ : Set (X n)) ×ˢ {y | signedLayerCoordinates (y,(0:ℝ))∈Ψ.source}) := by
  dsimp only
  obtain ⟨α,hUE,C,hC,hAll⟩ := exists_actual_complex_poisson_dephased_conormal_correction
    D hn A hA Ψ hΨ hΨi hSide hG hNorm hK₀ hK₀U a ha ha0 hK hProj η hTube
      (F := ∅) isCompact_empty (by simp) (Y := ∅) isCompact_empty (by simp) 0 0
  obtain ⟨Wr,Wi,_,_⟩ := hAll 1 zero_lt_one le_rfl
  simp only [Nat.zero_add] at Wr Wi
  exact ⟨α,hUE,Wr,Wi,realImagPair_contDiffOn Wr.correction_conormal_smooth Wi.correction_conormal_smooth⟩

end WeightedCalderon.GreenSource
