module
public import ActualSelectedPartialCollarMetricPaste
public import PhysicalInverseMetricExtension
import Mathlib.Tactic
/-! Actual measured source normal data construct ONE global smooth SPD metric in the SECOND physical coordinates, retaining the literal original second metric on the true interior and the first metric under the SAME actual exterior pullback. All jets/paste smoothness/inverse matching are derived. Codex AI; attributed exact measured paste and compact inverse metric extension reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.InterfaceGluing
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem exists_actual_selected_measured_inverse_metric_extension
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
    (Φ : OpenPartialHomeomorph Y Y)
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)) {r₁ r₂ : ℝ}
    (hFlow₁ : GeodesicFlowOn (fun _ => conductivityMetricField A₁)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set Y)) r₁ F₁)
    (hFlow₂ : GeodesicFlowOn (fun _ => conductivityMetricField A₂)
      (({0} : Set ℝ)×ˢfrontier (D.carrier : Set Y)) r₂ F₂)
    (P : ∀ x : frontier (D.carrier : Set Y),SourceNormalChartPair (A := B)
      (conductivityMetricField A₁) (conductivityMetricField A₂) F₁ F₂ x)
    (δ : ℝ) (hδ : 0<δ)
    (hImage : sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) ''
      ((univ : Set (frontier (D.carrier : Set Y)))×ˢIoo (-δ) δ)⊆Φ.source)
    (hPoint : ∀ q∈(univ : Set (frontier (D.carrier : Set Y)))×ˢIoo (-δ) δ,
      Φ (sourceBoundarySharedNormalEndpoint (A := B) F₁ (conductivityMetricField A₁) q)=
        sourceBoundarySharedNormalEndpoint (A := B) F₂ (conductivityMetricField A₂) q) 
    (K : Set Y) (hK : IsCompact K) (hKT : K⊆Φ.target)
    (hSide : ∀ x∈Φ.source,Φ x∈(D.carrier : Set Y) ↔ x∈(D.carrier : Set Y)) :
    ∃ (W : Set Y) (G : MetricField (m+1)),
      IsOpen W ∧ K⊆W ∧ W⊆Φ.target ∧ SmoothMetric univ G ∧
      EqOn G (pullbackMetric
        (physicalNormalPaste (D.carrier : Set Y)
          (pullbackMetric (conductivityMetricField A₂) Φ) (conductivityMetricField A₁))
        Φ.symm) W ∧
      EqOn G (conductivityMetricField A₂) (W∩(D.carrier : Set Y)) ∧
      EqOn (conductivityMetricField A₁) (pullbackMetric G Φ)
        ((Φ.source \ (D.carrier : Set Y))∩Φ ⁻¹' W) := by
  let M := physicalNormalPaste (D.carrier : Set Y)
    (pullbackMetric (conductivityMetricField A₂) Φ) (conductivityMetricField A₁)
  obtain ⟨hSmooth,hInside,hOutside⟩ :=
    actual_selected_partial_collar_metric_paste_of_wave_rapid D hn B he hs
      A₁ A₂ hA₁ hA₂ hEll₁ hEll₂ hRapid Φ hΦ hΦi F₁ F₂
      hFlow₁ hFlow₂ P δ hδ hImage hPoint
  obtain ⟨W,G,hW,hKW,hWT,hG,hAgree,hForward,hOriginal⟩ :=
    exists_actual_inverse_physical_metric_extension Φ hΦ hΦi M hSmooth K hK hKT
  refine ⟨W,G,hW,hKW,hWT,hG,hAgree,
    hOriginal (D.carrier : Set Y) (conductivityMetricField A₂) hSide hInside,?_⟩
  intro x hx
  exact (hOutside hx.1).trans (hForward ⟨hx.1.1,hx.2⟩)

end WeightedCalderon.GreenSource
