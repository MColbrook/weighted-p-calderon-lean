module
public import NormalJetSelectedInverseMetricExtension
public import ExteriorSmoothMetricCoerciveForm
 /-! True full normal metric jets construct the SAME two zero-outer-trace
exterior native forms, with actual coefficient readings, symmetry and coercivity.
The inverse-coordinate extension and literal exterior pullback are derived.
The geometric partial map and true Poincare bounds are explicit at this step;
the source geometry factory constructs them in the next integration.
Codex AI; actual jet-paste/inverse extension and
smooth-SPD native exterior-form/Poincare proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.PhysicalExterior MeasureTheory
open WeightedCalderon.WeakProblem WeightedCalderon.InterfaceGluing
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff ENNReal Sobolev Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
local notation "Y" => X (m+1)

theorem exists_actual_selected_exterior_metric_forms_of_normal_jets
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
    (hSide : ∀ x∈Phi.source,Phi x∈(D.carrier : Set Y) ↔ x∈(D.carrier : Set Y))
    (L : OpenPartialHomeomorph Y Y)
    (hL : ContDiff ℝ ∞ L) (hLi : ContDiff ℝ ∞ L.symm)
    (hLSb : Bornology.IsBounded L.source) (hLTb : Bornology.IsBounded L.target)
    (hClS : closure L.source⊆Phi.source) (hClT : closure L.target⊆Phi.target)
    (hEq : EqOn L Phi L.source)
    (hOut : Disjoint L.source (closure (D.carrier : Set Y)))
    [Boundary.C1ExtensionAtlas (m+1) L.source]
    [Boundary.C1ExtensionAtlas (m+1) L.target]
    (S1 S2 : Set Y)
    (hP1 : ∃ C : ℝ,0<C ∧
      ∀ u : partialDirichletH1 ⟨L.source,L.open_source⟩ S1,
        ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) L.source)‖)
    (hP2 : ∃ C : ℝ,0<C ∧
      ∀ u : partialDirichletH1 ⟨L.target,L.open_target⟩ S2,
        ‖u‖≤C*‖wkpGradientCLM (u : H1SpaceOn (m+1) L.target)‖) :
    ∃ (W : Set Y) (G : MetricField (m+1)),
      IsOpen W ∧ closure L.target⊆W ∧ W⊆Phi.target ∧ SmoothMetric univ G ∧
      EqOn G (pullbackMetric
        (physicalNormalPaste (D.carrier : Set Y) (pullbackMetric g2 Phi) g1)
        Phi.symm) W ∧
      EqOn G g2 (W∩(D.carrier : Set Y)) ∧
      EqOn g1 (pullbackMetric G Phi) L.source ∧
      EqOn g1 (pullbackMetric G L) L.source ∧
      ∃ (b1 : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ L.source)
        (b2 : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ L.target),
        (∀ i j,(b1 i j : Y→ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
            (fun x => divergenceCoeff g1 x i j)) ∧
        (∀ i j,(b2 i j : Y→ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) L.target]
            (fun x => divergenceCoeff G x i j)) ∧
        AESymmetricCoefficient b1 ∧ AESymmetricCoefficient b2 ∧
        IsCoercive (exteriorMatrixForm ⟨L.source,L.open_source⟩ S1 b1) ∧
        IsCoercive (exteriorMatrixForm ⟨L.target,L.open_target⟩ S2 b2) := by
  obtain ⟨W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hExterior⟩ :=
    exists_actual_selected_inverse_metric_extension_of_normal_jets
      D B g1 g2 hg1 hg2 Phi hPhi hPhii F1 F2 hFlow1
      P delta hdelta hImage hPoint hNormal
      (closure L.target) hLTb.isCompact_closure hClT hSide
  have hMetricPhi : EqOn g1 (pullbackMetric G Phi) L.source := by
    intro x hx
    have hxPhi := hClS (subset_closure hx)
    have hxNot : x∉(D.carrier : Set Y) :=
      fun hi => Set.disjoint_left.mp hOut hx (subset_closure hi)
    have hxTarget : Phi x∈L.target := by
      rw [←hEq hx]
      exact L.map_source hx
    exact hExterior ⟨⟨hxPhi,hxNot⟩,hKW (subset_closure hxTarget)⟩
  have hPullback := actual_metric_pullback_eq_on_of_local_map_eq
    L.source L.open_source L Phi hEq G
  have hMetricL : EqOn g1 (pullbackMetric G L) L.source :=
    fun x hx => (hMetricPhi hx).trans (hPullback hx).symm
  obtain ⟨b1,hRep1,hSym1,hCoercive1⟩ :=
    exists_actual_smooth_metric_coercive_exterior_form
      ⟨L.source,L.open_source⟩ hLSb S1 g1 hg1 hP1
  obtain ⟨b2,hRep2,hSym2,hCoercive2⟩ :=
    exists_actual_smooth_metric_coercive_exterior_form
      ⟨L.target,L.open_target⟩ hLTb S2 G hG hP2
  exact ⟨W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hMetricPhi,hMetricL,
    b1,b2,hRep1,hRep2,hSym1,hSym2,hCoercive1,hCoercive2⟩

end WeightedCalderon.GreenSource
