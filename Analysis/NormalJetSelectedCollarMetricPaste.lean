module
public import GlobalSourceCovariantMetricPaste
public import PhysicalLocalCollarMetricRepresentation
/-! Literal full inward-normal metric jets give the canonical partial-collar
smooth SPD paste. No measured DN wave, common original metric, desired paste
smoothness or matching certificate is input. The SAME real source normal
charts and common boundary-point/normal-time identification are retained.
Both metrics may differ in the interior.
Reuse: GlobalSourceCovariantMetricPaste and the actual local map/pullback
germ representation (with their Mathlib, PDEAtlas, EllipticPdes and pinned
OpenAICalderon attributions). New composition: Codex AI.
This is the geometric jet-input step of manuscript Theorem4.2. -/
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

theorem actual_selected_partial_collar_metric_paste_of_covariant_normal_jets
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
            (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1))) :
    let M := physicalNormalPaste (D.carrier : Set Y) (pullbackMetric g2 Phi) g1
    SmoothMetric Phi.source M ∧
      EqOn M (pullbackMetric g2 Phi) (Phi.source∩(D.carrier : Set Y)) ∧
      EqOn g1 M (Phi.source \ (D.carrier : Set Y)) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set Y) := B
  obtain ⟨H,hEq,_hEqInv,hH,hHi⟩ :=
    exists_actual_local_collar_homeomorphism_representation Phi hPhi hPhii
  have hPointH : ∀ q∈(univ : Set (frontier (D.carrier : Set Y))) ×ˢ Ioo (-delta) delta,
      physicalCollarTransition H
          (sourceBoundarySharedNormalEndpoint (A := B) F1 g1 q)=
        sourceBoundarySharedNormalEndpoint (A := B) F2 g2 q :=
    fun q hq => (hEq (hImage (mem_image_of_mem _ hq))).trans (hPoint q hq)
  obtain ⟨M1,M2,_hM1,hM2,_hSmooth1,hSmooth2,_hInside,_hOutside⟩ :=
    exists_source_physical_common_exterior_of_covariant_normal_jets
      D.carrier.isOpen H Phi.open_source Phi.open_target hH hHi
      g1 g2 hg1 hg2 F1 F2 hFlow1 P delta hdelta hImage hPointH hNormal
  let M := physicalNormalPaste (D.carrier : Set Y) (pullbackMetric g2 Phi) g1
  have hPullback := actual_metric_pullback_eq_on_of_local_map_eq
    Phi.source Phi.open_source (physicalCollarTransition H) Phi hEq g2
  have hSame : EqOn M M2 Phi.source := by
    intro x hx
    rw [hM2]
    by_cases hxD : x∈(D.carrier : Set Y)
    · simpa [M,physicalNormalPaste,hxD] using (hPullback hx).symm
    · simp [M,physicalNormalPaste,hxD]
  refine ⟨actual_smoothMetric_of_open_agreement
      Phi.source M2 M hSmooth2 hSame,?_,?_⟩
  · intro x hx
    simp [M,physicalNormalPaste,hx.2]
  · intro x hx
    simp [M,physicalNormalPaste,hx.2]

end WeightedCalderon.GreenSource
