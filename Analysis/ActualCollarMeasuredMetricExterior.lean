module
public import ActualCollarMeasuredNormalJets
public import GlobalSourceCovariantMetricPaste
import Mathlib.Tactic

/-! The literal physical wave-rapidity data produce a genuine common-exterior
smooth SPD metric pair on the ACTUAL source shared-flow collar. Every native
two-chart metric jet is DERIVED for those same charts, not supplied. The
physical tensor paste uses the actual global H and its inverse.
The uniformly smooth SPD coefficient graphs, actual wave-rapidity and real
source collar data remain explicit; original nonlinear critical-set DATA and
source-only collar construction are separate application steps.
Assembly: Codex AI; attributed fixed-chart measured
jets and actual covariant physical interface proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.InterfaceGluing
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem actual_shared_collar_common_exterior_of_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y))
    (he : ∀ i,ContDiff ℝ ∞ (fun z => (B.chart i) z))
    (hs : ∀ i,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
    (A₁ A₂ : MetricField (m+1))
    (hA₁ : SmoothMetric univ A₁) (hA₂ : SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : PhysicalMatrixWaveRapid D A₁ A₂ hA₁ hA₂ hEll₁ hEll₂)
    {V₁ V₂ : Set Y} (H : V₁ ≃ₜ V₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) V₁)
    (hPsi : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V₂)
    (F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) {r₁ r₂ : ℝ}
    (hFlow₁ : GeodesicFlowOn (fun _ => conductivityMetricField A₁)
      (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set Y)) r₁ F₁)
    (hFlow₂ : GeodesicFlowOn (fun _ => conductivityMetricField A₂)
      (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set Y)) r₂ F₂)
    (C : ∀ x : frontier (D.carrier : Set Y),SourceNormalChartPair (A := B)
      (conductivityMetricField A₁) (conductivityMetricField A₂) F₁ F₂ x)
    (δ : ℝ) (hδ : 0 < δ)
    (hImage : sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) ''
      ((univ : Set (frontier (D.carrier : Set Y))) ×ˢ Ioo (-δ) δ) ⊆ V₁)
    (hPoint : ∀ q ∈ (univ : Set (frontier (D.carrier : Set Y))) ×ˢ Ioo (-δ) δ,
      physicalCollarTransition H
          (sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) q) =
        sourceBoundarySharedNormalEndpoint (A := B) F₂ (conductivityMetricField A₂) q) :
    ∃ B₁ B₂ : MetricField (m+1),
      B₁=conductivityMetricField A₁ ∧
      B₂=physicalNormalPaste (D.carrier : Set Y)
        (pullbackMetric (conductivityMetricField A₂) (physicalCollarTransition H))
        (conductivityMetricField A₁) ∧
      SmoothMetric V₁ B₁ ∧ SmoothMetric V₁ B₂ ∧
      EqOn B₂ (pullbackMetric (conductivityMetricField A₂) (physicalCollarTransition H))
        (V₁ ∩ (D.carrier : Set Y)) ∧
      EqOn B₁ B₂ (V₁ \ (D.carrier : Set Y)) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y) := B
  apply exists_source_physical_common_exterior_of_covariant_normal_jets
    D.carrier.isOpen H hV₁ hV₂ hPhi hPsi
    (conductivityMetricField A₁) (conductivityMetricField A₂)
    (smoothMetric_conductivity A₁ hA₁.1 hA₁.2)
    (smoothMetric_conductivity A₂ hA₂.1 hA₂.2)
    F₁ F₂ hFlow₁ C δ hδ hImage hPoint
  intro x
  exact actual_shared_collar_normal_jets_of_wave_rapid D hn B he hs A₁ A₂ hA₁ hA₂
    hEll₁ hEll₂ hRapid F₁ F₂ hFlow₁ hFlow₂ x (C x)

end WeightedCalderon.GreenSource
