module
public import NormalJetSelectedCollarMetricPaste
public import PhysicalInverseMetricExtension
/-! Genuine full normal jets, not rapid wave data, construct an actual compact
inverse-coordinate metric extension. ONE global smooth SPD metric equals the
original second metric on the true interior and pulls back to the first on
the exterior. Same source charts/map and literal paste retained.
Codex AI; attributed actual jet-paste and inverse
metric compact extension reused. No PDE or boundary-form hypothesis is needed
for this geometric step. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem exists_actual_selected_inverse_metric_extension_of_normal_jets
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y))
    (g1 g2 : MetricField (m+1))
    (hg1 : SmoothMetric univ g1) (hg2 : SmoothMetric univ g2)
    (Phi : OpenPartialHomeomorph Y Y)
    (hPhi : ContDiffOn ℝ ∞ Phi Phi.source)
    (hPhii : ContDiffOn ℝ ∞ Phi.symm Phi.target)
    (F1 F2 : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1))
    {r1 : ℝ}
    (hFlow1 : GeodesicFlowOn (fun _ => g1)
      (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set Y)) r1 F1)
    (P : ∀ x : frontier (D.carrier : Set Y),
      SourceNormalChartPair (A := B) g1 g2 F1 F2 x)
    (delta : ℝ) (hdelta : 0<delta)
    (hImage : sourceBoundarySharedNormalEndpoint (A := B) F1 g1 ''
      ((univ : Set (frontier (D.carrier : Set Y))) ×ˢ Ioo (-delta) delta)
        ⊆ Phi.source)
    (hPoint : ∀ q∈(univ : Set (frontier (D.carrier : Set Y))) ×ˢ Ioo (-delta) delta,
      Phi (sourceBoundarySharedNormalEndpoint (A := B) F1 g1 q)=
        sourceBoundarySharedNormalEndpoint (A := B) F2 g2 q)
    (hNormal : ∀ x : frontier (D.carrier : Set Y),
      ∃ O : Set (X m), IsOpen O ∧
        flatProjection ((B.chart (P x).chartIndex) (x : Y))∈O ∧
        (∀ y∈O,(y,(0 : ℝ))∈(P x).S) ∧
        ∀ (k : ℕ) (y : X m), y∈O →
          iteratedFDerivWithin ℝ k
            (fun q : X m × ℝ =>
              pullbackMetric g1 (ambientNormalChart (P x).e₁)
                (CalderonPatch.BoundaryLayer.signedLayerCoordinates q))
            (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
          iteratedFDerivWithin ℝ k
            (fun q : X m × ℝ =>
              pullbackMetric g2 (ambientNormalChart (P x).e₂)
                (CalderonPatch.BoundaryLayer.signedLayerCoordinates q))
            (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)))
    (K : Set Y) (hK : IsCompact K) (hKT : K⊆Phi.target)
    (hSide : ∀ x∈Phi.source,Phi x∈(D.carrier : Set Y) ↔ x∈(D.carrier : Set Y)) :
    ∃ (W : Set Y) (G : MetricField (m+1)),
      IsOpen W ∧ K⊆W ∧ W⊆Phi.target ∧ SmoothMetric univ G ∧
      EqOn G (pullbackMetric
        (physicalNormalPaste (D.carrier : Set Y) (pullbackMetric g2 Phi) g1)
        Phi.symm) W ∧
      EqOn G g2 (W∩(D.carrier : Set Y)) ∧
      EqOn g1 (pullbackMetric G Phi)
        ((Phi.source \ (D.carrier : Set Y))∩Phi ⁻¹' W) := by
  let M := physicalNormalPaste (D.carrier : Set Y) (pullbackMetric g2 Phi) g1
  obtain ⟨hSmooth,hInside,hOutside⟩ :=
    actual_selected_partial_collar_metric_paste_of_covariant_normal_jets
      D B g1 g2 hg1 hg2 Phi hPhi hPhii F1 F2 hFlow1
      P delta hdelta hImage hPoint hNormal
  obtain ⟨W,G,hW,hKW,hWT,hG,hAgree,hForward,hOriginal⟩ :=
    exists_actual_inverse_physical_metric_extension Phi hPhi hPhii M hSmooth K hK hKT
  refine ⟨W,G,hW,hKW,hWT,hG,hAgree,
    hOriginal (D.carrier : Set Y) g2 hSide hInside,?_⟩
  intro x hx
  exact (hOutside hx.1).trans (hForward ⟨hx.1.1,hx.2⟩)

end WeightedCalderon.GreenSource
