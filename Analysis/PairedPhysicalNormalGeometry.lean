module
public import SourcePhysicalMeasuredSymbol

/-! One genuine source atlas and ONE common normal box for two actual
smooth SPD conductivities. The two normal charts are independently
constructed from the real geodesic source theorem; their boundary faces
are the SAME actual source parametrization. Intersecting the true open
sources/parameter cores constructs a compact box and top-compatible cutoff
before every amplitude, frequency, layer order and wavelength. No paired
chart/box/normal-form or matched-jet certificate is supplied. This geometric
source construction makes no equality-of-metrics conclusion. New Codex AI
Codex AI; attributed geodesic/atlas/box proofs retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance pairedPhysicalNormalDim : NeZero (m+1) := ⟨by omega⟩

theorem physical_first_normal_boundary_center_eq
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (P : Space (m+1)) (hPs : P∈(B.chart i).source)
    (hPb : P∈frontier (D.carrier : Set (Space (m+1)))) :
    signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))=
      (physicalNormalFirstToLast m).symm ((B.chart i) P) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  have hB0 : (B.chart i) P (Fin.last m)=0 := by
    simpa [PDE.Common.lastIndex,Fin.last] using (chartLastCoordinate_eq_zero_iff i hPs).2 hPb
  apply (physicalNormalFirstToLast m).injective
  rw [physicalNormalFirstToLast_face,(physicalNormalFirstToLast m).apply_symm_apply,
    flatEmbedding_flatProjection_of_last_eq_zero hB0]

theorem exists_source_paired_physical_normal_geometry
    (D : SmoothBoundedDomain (m+1)) :
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      (∀ P∈frontier (D.carrier : Set (Space (m+1))),∃ i : Fin B.N,P∈(B.chart i).source) ∧
      ∀ (i : Fin B.N) (P : Space (m+1)),P∈(B.chart i).source →
        P∈frontier (D.carrier : Set (Space (m+1))) →
        ∀ (A₁ A₂ : CalderonN.MetricField (m+1)) (hA₁ : CalderonN.SmoothMetric univ A₁)
          (hA₂ : CalderonN.SmoothMetric univ A₂),
        ∃ (Ψ₁ Ψ₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
          (hG₁ : CalderonN.SmoothMetric Ψ₁.source
            (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁))
          (hG₂ : CalderonN.SmoothMetric Ψ₂.source
            (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂)),
          CalderonPatch.HasNormalMetricBlock 0
            (CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁) Ψ₁.source ∧
          CalderonPatch.HasNormalMetricBlock 0
            (CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂) Ψ₂.source ∧
          Ψ₁ (signedLayerCoordinates (flatProjection ((B.chart i) P),0))=P ∧
          Ψ₂ (signedLayerCoordinates (flatProjection ((B.chart i) P),0))=P ∧
          P∈Ψ₁.target ∧ P∈Ψ₂.target ∧
          Ψ₁.target⊆(B.chart i).source ∧ Ψ₂.target⊆(B.chart i).source ∧
          ContDiffOn ℝ ∞ Ψ₁ Ψ₁.source ∧ ContDiffOn ℝ ∞ Ψ₁.symm Ψ₁.target ∧
          ContDiffOn ℝ ∞ Ψ₂ Ψ₂.source ∧ ContDiffOn ℝ ∞ Ψ₂.symm Ψ₂.target ∧
          (∀ z∈Ψ₁.source,Ψ₁ z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) ∧
          (∀ z∈Ψ₂.source,Ψ₂ z∈(D.carrier : Set (Space (m+1))) ↔ 0<z 0) ∧
          (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ₁.source →
            Ψ₁ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
          (∀ y : Space m,signedLayerCoordinates (y,0)∈Ψ₂.source →
            Ψ₂ (signedLayerCoordinates (y,0))=(B.chart i).symm (flatEmbedding y)) ∧
          let U := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁ ∩
            @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
          IsOpen U ∧ flatProjection ((B.chart i) P)∈U ∧
          ∃ (l r : Fin (m+1) → ℝ) (η : ContDiffBump (0 : ℝ)) (V : Set (Space m)),
            l≤r ∧ l 0=0 ∧ η.rOut<r 0 ∧
            MapsTo (WithLp.toLp 2) (Icc l r) (Ψ₁.source∩Ψ₂.source) ∧
            MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U ∧
            IsOpen V ∧ flatProjection ((B.chart i) P)∈V ∧ V⊆U ∧
            (∀ y∈V,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ) ∧
            ∀ K : Set (Space m),K⊆V →
              K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' (Ψ₁.source∩Ψ₂.source) := by
  obtain ⟨B,he,hs,hcover,hcoords⟩ := exists_source_first_normal_coordinates D
  refine ⟨B,he,hs,hcover,?_⟩
  intro i P hPs hPb A₁ A₂ hA₁ hA₂
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  obtain ⟨Ψ₁,hq₁,hP₁,hPT₁,hT₁,hΨ₁,hΨi₁,hG₁,hN₁,hside₁,hface₁⟩ :=
    hcoords i P hPs hPb (conductivityMetricField A₁) (smoothMetric_conductivity A₁ hA₁.1 hA₁.2)
  obtain ⟨Ψ₂,hq₂,hP₂,hPT₂,hT₂,hΨ₂,hΨi₂,hG₂,hN₂,hside₂,hface₂⟩ :=
    hcoords i P hPs hPb (conductivityMetricField A₂) (smoothMetric_conductivity A₂ hA₂.1 hA₂.2)
  have hcenter := physical_first_normal_boundary_center_eq D B i P hPs hPb
  let U₁ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁
  let U₂ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
  let U := U₁∩U₂
  have hU₁ : IsOpen U₁ := isOpen_physicalLayerParameterCore i Ψ₁
  have hU₂ : IsOpen U₂ := isOpen_physicalLayerParameterCore i Ψ₂
  have hc₁ : flatProjection ((B.chart i) P)∈U₁ :=
    physicalLayerParameterCore_contains_center i Ψ₁ P hPs hPb (hcenter.symm ▸ hq₁)
  have hc₂ : flatProjection ((B.chart i) P)∈U₂ :=
    physicalLayerParameterCore_contains_center i Ψ₂ P hPs hPb (hcenter.symm ▸ hq₂)
  have hU : IsOpen U := hU₁.inter hU₂
  have hc : flatProjection ((B.chart i) P)∈U := ⟨hc₁,hc₂⟩
  have hq : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))∈Ψ₁.source∩Ψ₂.source :=
    ⟨hc₁.1,hc₂.1⟩
  obtain ⟨l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube⟩ :=
    exists_physical_layer_box_and_cutoff (Ψ₁.open_source.inter Ψ₂.open_source) hU _ hc hq
  refine ⟨Ψ₁,Ψ₂,hG₁,hG₂,hN₁,hN₂,?_,?_,hPT₁,hPT₂,hT₁,hT₂,hΨ₁,hΨi₁,hΨ₂,hΨi₂,
    hside₁,hside₂,hface₁,hface₂,hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube⟩
  · rw [hcenter]
    exact hP₁
  · rw [hcenter]
    exact hP₂

end WeightedCalderon.GreenSource
