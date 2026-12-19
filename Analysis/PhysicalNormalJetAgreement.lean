module
public import PhysicalNormalCoefficientAgreement
public import CoordinateMeasuredBoundaryJets

/-! Actual physical coefficient agreement determines EVERY pointwise
pure normal jet of the real pulled-back conductivity metrics in the
SAME source-built paired charts. The coefficient predicate is destructed;
real compact squared tests are constructed and every scalar integral
input to the pure coordinate induction is derived. The resulting jet
predicate is ONLY a conclusion; no matched jets/manifold DirichletData
certificate is supplied. Actual native-within normal convention conversion
and common exterior realization remain separate. Codex AI
Codex AI; attributed physical/square-test/jet algebra retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
def PhysicalMeasuredNormalJetAgreement
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (P : Space (m+1)) (A₁ A₂ : CalderonN.MetricField (m+1)) : Prop :=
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
        (∀ K : Set (Space m),K⊆V →
          K ×ˢ Icc (-η.rOut) η.rOut⊆signedLayerCoordinates ⁻¹' (Ψ₁.source∩Ψ₂.source)) ∧
        ∀ (k : ℕ) (j l : Fin (m+1)),
          EqOn (normalJetAt (fun z => CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁ z j l) k)
            (normalJetAt (fun z => CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂ z j l) k) V
theorem physical_normal_jet_agreement_of_coefficient_agreement
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m)
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (P : Space (m+1)) (A₁ A₂ : CalderonN.MetricField (m+1))
    (hCoeff : PhysicalMeasuredNormalCoefficientAgreement D B i P A₁ A₂) :
    PhysicalMeasuredNormalJetAgreement D B i P A₁ A₂ := by
  obtain ⟨Ψ₁,Ψ₂,hG₁,hG₂,hN₁,hN₂,hP₁,hP₂,hPT₁,hPT₂,hT₁,hT₂,hΨ₁,hΨi₁,hΨ₂,hΨi₂,
    hside₁,hside₂,hface₁,hface₂,hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube,hMeasurements⟩ := hCoeff
  let U := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁ ∩
    @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
  let g₁ := CalderonN.pullbackMetric (conductivityMetricField A₁) Ψ₁
  let g₂ := CalderonN.pullbackMetric (conductivityMetricField A₂) Ψ₂
  have hF₁ : MapsTo normalFacePoint U Ψ₁.source := fun y hy => by
    simpa only [Set.mem_preimage,signedLayerCoordinates_face] using hy.1.1
  have hF₂ : MapsTo normalFacePoint U Ψ₂.source := fun y hy => by
    simpa only [Set.mem_preimage,signedLayerCoordinates_face] using hy.2.1
  have hVS : V⊆WithLp.ofLp ⁻¹' Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0) := by
    intro y hy
    exact ⟨fun j => (hVbox y hy j).1.le,fun j => (hVbox y hy j).2.le⟩
  have hIntegral : BoundaryRapid.CoordinateFaceIntegralAgreement Ψ₁.open_source Ψ₂.open_source
      g₁ g₂ hG₁ hG₂ hF₁ hF₂ l r V := by
    intro ξ hξ
    dsimp only
    intro k a ha hac has
    let b (y : Space m) : ℂ := a y
    have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
    have hb0 (y : Space m) (hy : y∉tsupport a) : b y=0 := by
      simp [b,image_eq_zero_of_notMem_tsupport hy]
    exact hMeasurements (tsupport a) hac has b hb hb0 ξ hξ k
  have hJ := BoundaryRapid.coordinate_normalMetricJets_eqOn_of_coefficient_integrals hn
    Ψ₁.open_source Ψ₂.open_source g₁ g₂ hG₁ hG₂ hN₁ hN₂ hU hV hF₁ hF₂ hQU hVS hIntegral
  exact ⟨Ψ₁,Ψ₂,hG₁,hG₂,hN₁,hN₂,hP₁,hP₂,hPT₁,hPT₂,hT₁,hT₂,hΨ₁,hΨi₁,hΨ₂,hΨi₂,
    hside₁,hside₂,hface₁,hface₂,hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube,hJ⟩

end WeightedCalderon.GreenSource
