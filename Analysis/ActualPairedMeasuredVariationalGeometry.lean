module
public import ActualSourcePairedExteriorH1
public import ActualPairedExteriorVariationalGeometry
public import ActualSelectedMeasuredExteriorForms
public import ActualSelectedNormalEnlargement
public import SelectedExteriorPoincareOnOpen
public import SourcePairedNormalExteriorAtlases
public import PhysicalLocalMapClosureAgreement
public import PhysicalPartialDirichletEquivalence
import Mathlib.Tactic
/-! ONE actual source-selected paired enlarged variational geometry with the true measured smooth-SPD metric matching in SECOND original physical coordinates. Actual wave data derive all jets; the literal inverse paste extension and native coefficients/coercivity are constructed for the SAME flows/P/H/width/rooms/trace atlases/J. No supplied matching, jet, collar or form certificate. Codex AI; attributed source geometry, exact measured jets, inverse extension and actual native forms reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.ConductivityMetric WeightedCalderon.InterfaceGluing
open SobolevSpace.WeakChangeOfVariables MeasureTheory
open scoped ContDiff Sobolev ENNReal Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_paired_measured_variational_geometry
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (A₁ A₂ : MetricField (m+1))
    (hA₁ : SmoothMetric univ A₁) (hA₂ : SmoothMetric univ A₂)
    {β₁ β₂ : ℝ}
    (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₁ hA₁ 1)) β₁)
    (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A₂ hA₂ 1)) β₂)
    (hRapid : PhysicalMatrixWaveRapid D A₁ A₂ hA₁ hA₂ hEll₁ hEll₂)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
    let g₁ := conductivityMetricField A₁
    let g₂ := conductivityMetricField A₂
    ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
      (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
      (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
      (r₁ r₂ : ℝ)
      (F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)) (δ : ℝ),
      0<r₁ ∧ 0<r₂ ∧ 0<δ ∧
      GeodesicFlowOn (fun _ => g₁)
        (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₁ F₁ ∧
      GeodesicFlowOn (fun _ => g₂)
        (({0} : Set ℝ)×ˢfrontier (D.carrier : Set (X (m+1)))) r₂ F₂ ∧
      let E₁ := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
      let E₂ := sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂
      let V := (univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ) δ
      let O₁ := E₁ '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0)
      let O₂ := E₂ '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) 0)
      let S₁ := range (fun q : frontier (D.carrier : Set (X (m+1))) => E₁ (q,-δ/2))
      let S₂ := range (fun q : frontier (D.carrier : Set (X (m+1))) => E₂ (q,-δ/2))
      ∃ P : ∀ x : frontier (D.carrier : Set (X (m+1))),
        SourceNormalChartPair (A := B) g₁ g₂ F₁ F₂ x,
        (∀ q∈V,∃ x,q∈(P x).N) ∧
        IsOpen (E₁ '' V) ∧ IsOpen (E₂ '' V) ∧
      ∃ (H₁ : V≃ₜ(E₁ '' V)) (H₂ : V≃ₜ(E₂ '' V)),
        (∀ q,(H₁ q : X (m+1))=E₁ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) ∧
        (∀ q,(H₂ q : X (m+1))=E₂ (q : frontier (D.carrier : Set (X (m+1)))×ℝ)) ∧
        (∀ q∈V,(E₁ q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2) ∧
          (E₂ q∈(D.carrier : Set (X (m+1))) ↔ 0<q.2)) ∧
      ∃ (Φ L : OpenPartialHomeomorph (X (m+1)) (X (m+1))),
        Φ.source=E₁ '' V ∧ Φ.target=E₂ '' V ∧
        ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
        Φ.source⊆U ∧ Φ.target⊆U ∧
        EqOn Φ id (frontier (D.carrier : Set (X (m+1)))) ∧
        (∀ q∈V,Φ (E₁ q)=E₂ q ∧ Φ.symm (E₂ q)=E₁ q) ∧
        (∀ z∈Φ.source,Φ z∈(D.carrier : Set (X (m+1))) ↔
          z∈(D.carrier : Set (X (m+1)))) ∧
        L.source=O₁ ∧ L.target=O₂ ∧
        ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ L.symm ∧
        Bornology.IsBounded L.source ∧ Bornology.IsBounded L.target ∧
        Disjoint L.source (closure (D.carrier : Set (X (m+1)))) ∧
        Disjoint L.target (closure (D.carrier : Set (X (m+1)))) ∧
        closure L.source⊆Φ.source ∧ closure L.target⊆Φ.target ∧
        EqOn L Φ (closure L.source) ∧ EqOn L.symm Φ.symm (closure L.target) ∧
        EqOn L id (frontier (D.carrier : Set (X (m+1)))) ∧
        frontier L.source=frontier (D.carrier : Set (X (m+1)))∪S₁ ∧
        frontier L.target=frontier (D.carrier : Set (X (m+1)))∪S₂ ∧
        IsCompact S₁ ∧ IsCompact S₂ ∧
        Disjoint S₁ (frontier (D.carrier : Set (X (m+1)))) ∧
        Disjoint S₂ (frontier (D.carrier : Set (X (m+1)))) ∧
      ∃ Dhat₁ Dhat₂ : SmoothBoundedDomain (m+1),
        (Dhat₁.carrier : Set (X (m+1)))=(D.carrier : Set (X (m+1)))∪
          E₁ '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) (δ/2)) ∧
        (Dhat₂.carrier : Set (X (m+1)))=(D.carrier : Set (X (m+1)))∪
          E₂ '' ((univ : Set (frontier (D.carrier : Set (X (m+1)))))×ˢIoo (-δ/2) (δ/2)) ∧
        closure (D.carrier : Set (X (m+1)))⊆Dhat₁.carrier ∧
        closure (D.carrier : Set (X (m+1)))⊆Dhat₂.carrier ∧
        (Dhat₁.carrier : Set (X (m+1)))⊆(D.carrier : Set (X (m+1)))∪U ∧
        (Dhat₂.carrier : Set (X (m+1)))⊆(D.carrier : Set (X (m+1)))∪U ∧
        (Dhat₁.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1)))=L.source ∧
        (Dhat₂.carrier : Set (X (m+1))) \ closure (D.carrier : Set (X (m+1)))=L.target ∧
        frontier (Dhat₁.carrier : Set (X (m+1)))=S₁ ∧
        frontier (Dhat₂.carrier : Set (X (m+1)))=S₂ ∧
      ∃ B₁ : Boundary.C1ExtensionAtlas (m+1) L.source,
      ∃ B₂ : Boundary.C1ExtensionAtlas (m+1) L.target,
        letI : Boundary.C1ExtensionAtlas (m+1) L.source := B₁
        letI : Boundary.C1ExtensionAtlas (m+1) L.target := B₂
        ∃ C₁ C₂ : ℝ,0<C₁ ∧ 0<C₂ ∧
          (∀ u : partialDirichletH1 ⟨L.source,L.open_source⟩ S₁,
            ‖u‖≤C₁*‖wkpGradientCLM (u : H1SpaceOn (m+1) L.source)‖) ∧
          (∀ u : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂,
            ‖u‖≤C₂*‖wkpGradientCLM (u : H1SpaceOn (m+1) L.target)‖) ∧
        ∃ (W : Set (X (m+1))) (G : MetricField (m+1)),
          IsOpen W ∧ closure L.target⊆W ∧ W⊆Φ.target ∧ SmoothMetric univ G ∧
          EqOn G (pullbackMetric
            (physicalNormalPaste (D.carrier : Set (X (m+1)))
              (pullbackMetric g₂ Φ) g₁) Φ.symm) W ∧
          EqOn G g₂ (W∩(D.carrier : Set (X (m+1)))) ∧
          EqOn g₁ (pullbackMetric G Φ) L.source ∧
          EqOn g₁ (pullbackMetric G L) L.source ∧
        ∃ (b₁ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ L.source)
          (b₂ : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ L.target),
          (∀ i j,(b₁ i j : X (m+1)→ℝ)
            =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
              (fun x => divergenceCoeff g₁ x i j)) ∧
          (∀ i j,(b₂ i j : X (m+1)→ℝ)
            =ᵐ[SobolevSpace.domainMeasure (m+1) L.target]
              (fun x => divergenceCoeff G x i j)) ∧
          AESymmetricCoefficient b₁ ∧ AESymmetricCoefficient b₂ ∧
          IsCoercive (exteriorMatrixForm ⟨L.source,L.open_source⟩ S₁ b₁) ∧
          IsCoercive (exteriorMatrixForm ⟨L.target,L.open_target⟩ S₂ b₂) ∧
        ∃ J : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂ ≃L[ℝ]
              partialDirichletH1 ⟨L.source,L.open_source⟩ S₁,
          (∀ (hL : ContDiff ℝ 1 L) (hLi : ContDiff ℝ 1 L.symm)
              (hTarget : Bornology.IsBounded L.target)
              (u : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂),
            (J u : H1SpaceOn (m+1) L.source)=
              boundedW1pPullbackCLM hL hLi hTarget u.val) ∧
          (∀ u,
            ((wkpBaseCoordinateCLM (J u : H1SpaceOn (m+1) L.source) : X (m+1)→ℝ)
              =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
                fun x => wkpBaseCoordinateCLM
                  (u : H1SpaceOn (m+1) L.target) (Φ x)) ∧
            ((fun x => wkpGradientCLM (J u : H1SpaceOn (m+1) L.source) x)
              =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
                fun x => WithLp.toLp 2 ((coordinateJacobian Φ x)ᵀ *ᵥ
                  (fun j => wkpGradientCLM
                    (u : H1SpaceOn (m+1) L.target) (Φ x) j)))) ∧
          (∀ u,innerFractionalTrace D ⟨L.source,L.open_source⟩
              (J u : H1SpaceOn (m+1) L.source)=
            innerFractionalTrace D ⟨L.target,L.open_target⟩
              (u : H1SpaceOn (m+1) L.target)) ∧
          ∀ (g : MetricField (m+1))
            (u v : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂),
            (IntegrableOn (physicalH1MetricDirichletDensity g
              (u : H1SpaceOn (m+1) L.target) (v : H1SpaceOn (m+1) L.target)) L.target ↔
              IntegrableOn (physicalH1MetricDirichletDensity (pullbackMetric g Φ)
                (J u : H1SpaceOn (m+1) L.source)
                (J v : H1SpaceOn (m+1) L.source)) L.source) ∧
            (∫ x in L.source,physicalH1MetricDirichletDensity (pullbackMetric g Φ)
              (J u : H1SpaceOn (m+1) L.source) (J v : H1SpaceOn (m+1) L.source) x)=
            ∫ y in L.target,physicalH1MetricDirichletDensity g
              (u : H1SpaceOn (m+1) L.target) (v : H1SpaceOn (m+1) L.target) y := by
  let g₁ := conductivityMetricField A₁
  let g₂ := conductivityMetricField A₂
  have hg₁ : SmoothMetric univ g₁ := smoothMetric_conductivity A₁ hA₁.1 hA₁.2
  have hg₂ : SmoothMetric univ g₂ := smoothMetric_conductivity A₂ hA₂.1 hA₂.2
  obtain ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    P,hCover,hOpen₁,hOpen₂,H₁,H₂,hH₁,hH₂,hSides,Φ,L,
    hΦS,hΦT,hΦ,hΦi,hPhiSub₁,hPhiSub₂,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT,hL,hLi,hLSb,hLTb,hOut₁,hOut₂,hClS,hClT,hClEq,hClInvEq,hLFix,
    hFront₁,hFront₂,hS₁,hS₂,hDis₁,hDis₂,
    Dhat₁,Dhat₂,hDhat₁,hDhat₂,hDCl₁,hDCl₂,hDSub₁,hDSub₂,
    hDExt₁,hDExt₂,hDFront₁,hDFront₂,
    B₁,B₂,C₁,C₂,hC₁,hC₂,hP₁,hP₂,J,hJBound,hJGraph,hJTrace,hJEnergy⟩ :=
    exists_actual_paired_exterior_variational_geometry D g₁ g₂ hg₁ hg₂ U hU hΓU
  letI : Boundary.C1ExtensionAtlas (m+1) L.source := B₁
  letI : Boundary.C1ExtensionAtlas (m+1) L.target := B₂
  let S₁ := range (fun q : frontier (D.carrier : Set (X (m+1))) =>
    sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (q,-δ/2))
  let S₂ := range (fun q : frontier (D.carrier : Set (X (m+1))) =>
    sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ (q,-δ/2))
  obtain ⟨W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hMetricPhi,hMetricL,
    b₁,b₂,hRep₁,hRep₂,hSym₁,hSym₂,hCoercive₁,hCoercive₂⟩ :=
    exists_actual_selected_measured_exterior_metric_forms D hn B he hs
      A₁ A₂ hA₁ hA₂ hEll₁ hEll₂ hRapid Φ hΦ hΦi
      F₁ F₂ hF₁ hF₂ P δ hδ hΦS.symm.subset (fun q hq => (hPhiSame q hq).1)
      hPhiSide L hL hLi hLSb hLTb hClS hClT
      (fun x hx => hClEq (subset_closure hx)) hOut₁ S₁ S₂
      ⟨C₁,hC₁,hP₁⟩ ⟨C₂,hC₂,hP₂⟩
  exact ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    P,hCover,hOpen₁,hOpen₂,H₁,H₂,hH₁,hH₂,hSides,Φ,L,
    hΦS,hΦT,hΦ,hΦi,hPhiSub₁,hPhiSub₂,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT,hL,hLi,hLSb,hLTb,hOut₁,hOut₂,hClS,hClT,hClEq,hClInvEq,hLFix,
    hFront₁,hFront₂,hS₁,hS₂,hDis₁,hDis₂,
    Dhat₁,Dhat₂,hDhat₁,hDhat₂,hDCl₁,hDCl₂,hDSub₁,hDSub₂,
    hDExt₁,hDExt₂,hDFront₁,hDFront₂,
    B₁,B₂,C₁,C₂,hC₁,hC₂,hP₁,hP₂,
    W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hMetricPhi,hMetricL,
    b₁,b₂,hRep₁,hRep₂,hSym₁,hSym₂,hCoercive₁,hCoercive₂,
    J,hJBound,hJGraph,hJTrace,hJEnergy⟩

end WeightedCalderon.GreenSource
