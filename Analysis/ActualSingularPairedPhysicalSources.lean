module
public import ActualSourcePairedExteriorH1
public import ActualPairedMeasuredVariationalGeometry
public import ActualPairedSingularMetricL2Source
public import ActualEqualSingularDataFullMatrixWaves
public import ActualPairedExteriorVariationalGeometry
public import ActualSelectedMeasuredExteriorForms
public import ActualSelectedNormalEnlargement
public import SelectedExteriorPoincareOnOpen
public import SourcePairedNormalExteriorAtlases
public import PhysicalLocalMapClosureAgreement
public import PhysicalPartialDirichletEquivalence
import Mathlib.Tactic
/-! ORIGINAL actual quadratic DATA construct ONE genuine paired physical exterior variational system and compare ALL rough metric-L2 sources. The actual source atlas/normal flows/width/rooms/Dhat/trace/Poincare, SAME-P measured jets, literal inverse-paste metric matching, native forms, coercivity, SAME J and true isometric load transform are ALL constructed and retained. Original global SPD coefficient extensions matching real tensors near the frontier remain explicit until the nonlinear infinity bridge. No desired collar/metric-jet/matching/load/source certificate. Codex AI; attributed exact original DATA-to-wave and selected measured/source proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.ConductivityMetric WeightedCalderon.InterfaceGluing
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource WeightedCalderon.ExteriorHilbert
open SobolevSpace.WeakChangeOfVariables MeasureTheory
open scoped ContDiff Sobolev ENNReal Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]


variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_singular_DATA_paired_physical_sources
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1) (hp : 1<p) (hp2 : p<2)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hData : actualSingularDataForm D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁=
      actualSingularDataForm D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂)
    (U₁ U₂ : Set (Space (m+1))) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (A₁ A₂ : CalderonN.MetricField (m+1))
    (hA₁ : CalderonN.SmoothMetric univ A₁) (hA₂ : CalderonN.SmoothMetric univ A₂)
    (hMatch₁ : EqOn A₁ (fun x i j => LinearizedLocal.coefficient p γ₁ a₁ i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U₁))
    (hMatch₂ : EqOn A₂ (fun x i j => LinearizedLocal.coefficient p γ₂ a₂ i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U₂))
    (hBoundary₁ : frontier (D.carrier : Set (Space (m+1)))⊆U₁)
    (hBoundary₂ : frontier (D.carrier : Set (Space (m+1)))⊆U₂) 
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
        Φ.source⊆(U∩(U₁∩U₂)) ∧ Φ.target⊆(U∩(U₁∩U₂)) ∧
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
        (Dhat₁.carrier : Set (X (m+1)))⊆(D.carrier : Set (X (m+1)))∪(U∩(U₁∩U₂)) ∧
        (Dhat₂.carrier : Set (X (m+1)))⊆(D.carrier : Set (X (m+1)))∪(U∩(U₁∩U₂)) ∧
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
          frontier (D.carrier : Set (X (m+1)))⊆Φ.source ∧
          frontier (D.carrier : Set (X (m+1)))⊆W ∧
          EqOn (fun x i j => divergenceCoeff g₁ x i j)
            (fun x i j => LinearizedLocal.coefficient p γ₁ a₁ i j x)
            (Φ.source∩(D.carrier : Set (X (m+1)))) ∧
          EqOn (fun x i j => divergenceCoeff G x i j)
            (fun x i j => LinearizedLocal.coefficient p γ₂ a₂ i j x)
            (W∩(D.carrier : Set (X (m+1)))) ∧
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
        ∃ hB₁ : IsCoercive (exteriorMatrixForm ⟨L.source,L.open_source⟩ S₁ b₁),
        ∃ hB₂ : IsCoercive (exteriorMatrixForm ⟨L.target,L.open_target⟩ S₂ b₂),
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
          (∃ (T : Lp ℝ 2 (metricVolumeMeasure L.target G) ≃ₗᵢ[ℝ]
                Lp ℝ 2 (metricVolumeMeasure L.source g₁))
            (N₁ : Lp ℝ 2 (metricVolumeMeasure L.source g₁) →L[ℝ] DerivLp (m+1) 2 L.source)
            (N₂ : Lp ℝ 2 (metricVolumeMeasure L.target G) →L[ℝ] DerivLp (m+1) 2 L.target),
            (∀ f,(T f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure L.source g₁]
              (fun x => f (L x))) ∧
            (∀ f,(T.symm f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure L.target G]
              (fun y => f (L.symm y))) ∧
            (∀ f,(N₁ f : X (m+1)→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
              (fun x => chartVolume g₁ x*f x)) ∧
            (∀ f,(N₂ f : X (m+1)→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) L.target]
              (fun x => chartVolume G x*f x)) ∧
            ∀ f : Lp ℝ 2 (metricVolumeMeasure L.target G),
              J ((exteriorMatrixSource ⟨L.target,L.open_target⟩ S₂ b₂ hB₂
                (actualSingularInteriorSpace D hp γ₂ a₂ hγ₂ ha₂).toSubmodule (actualSingularExteriorInteriorLift D hp hp2 γ₂ a₂ hγ₂ ha₂ hne₂ ⟨L.target,L.open_target⟩ S₂) (N₂ f)).1)=
              (exteriorMatrixSource ⟨L.source,L.open_source⟩ S₁ b₁ hB₁
                (actualSingularInteriorSpace D hp γ₁ a₁ hγ₁ ha₁).toSubmodule (actualSingularExteriorInteriorLift D hp hp2 γ₁ a₁ hγ₁ ha₁ hne₁ ⟨L.source,L.open_source⟩ S₁) (N₁ (T f))).1) ∧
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
  obtain ⟨α₁,hEll₁,α₂,hEll₂,hRapid⟩ :=
    exists_actual_equal_singular_data_full_matrix_wave_rapid D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hData U₁ U₂ hU₁ hU₂ A₁ A₂ hA₁ hA₂ hMatch₁ hMatch₂ hBoundary₁ hBoundary₂
  let g₁ := conductivityMetricField A₁
  let g₂ := conductivityMetricField A₂
  have hg₁ : SmoothMetric univ g₁ := smoothMetric_conductivity A₁ hA₁.1 hA₁.2
  have hRoom : IsOpen (U∩(U₁∩U₂)) := hU.inter (hU₁.inter hU₂)
  have hΓRoom : frontier (D.carrier : Set (X (m+1)))⊆U∩(U₁∩U₂) :=
    fun x hx => ⟨hΓU hx,hBoundary₁ hx,hBoundary₂ hx⟩
  obtain ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    P,hCover,hOpen₁,hOpen₂,H₁,H₂,hH₁,hH₂,hSides,Φ,L,
    hΦS,hΦT,hΦ,hΦi,hPhiSub₁,hPhiSub₂,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT,hL,hLi,hLSb,hLTb,hOut₁,hOut₂,hClS,hClT,hClEq,hClInvEq,hLFix,
    hFront₁,hFront₂,hS₁,hS₂,hDis₁,hDis₂,
    Dhat₁,Dhat₂,hDhat₁,hDhat₂,hDCl₁,hDCl₂,hDSub₁,hDSub₂,
    hDExt₁,hDExt₂,hDFront₁,hDFront₂,
    B₁,B₂,C₁,C₂,hC₁,hC₂,hP₁,hP₂,
    W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hMetricPhi,hMetricL,
    b₁,b₂,hRep₁,hRep₂,hSym₁,hSym₂,hCoercive₁,_hCoercive₂,
    J,hJBound,hJGraph,hJTrace,hJEnergy⟩ :=
    exists_actual_source_paired_measured_variational_geometry D hn A₁ A₂ hA₁ hA₂
      hEll₁ hEll₂ hRapid (U∩(U₁∩U₂)) hRoom hΓRoom
  letI : Boundary.C1ExtensionAtlas (m+1) L.source := B₁
  letI : Boundary.C1ExtensionAtlas (m+1) L.target := B₂
  let S₁ := range (fun q : frontier (D.carrier : Set (X (m+1))) =>
    sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁ (q,-δ/2))
  let S₂ := range (fun q : frontier (D.carrier : Set (X (m+1))) =>
    sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂ (q,-δ/2))
  have hΓS : frontier (D.carrier : Set (X (m+1)))⊆frontier L.source := by
    rw [hFront₁]
    exact subset_union_left
  have hΓT : frontier (D.carrier : Set (X (m+1)))⊆frontier L.target := by
    rw [hFront₂]
    exact subset_union_left
  have hΓW : frontier (D.carrier : Set (X (m+1)))⊆W :=
    fun x hx => hKW (frontier_subset_closure (hΓT hx))
  have hΓPhi : frontier (D.carrier : Set (X (m+1)))⊆Φ.source := by
    intro x hx
    rw [hΦS]
    refine ⟨(⟨x,hx⟩,0),⟨mem_univ _,by constructor <;> linarith⟩,?_⟩
    exact sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ ⟨x,hx⟩
  have hOriginal₁ : EqOn (fun x i j => divergenceCoeff g₁ x i j)
      (fun x i j => LinearizedLocal.coefficient p γ₁ a₁ i j x)
      (Φ.source∩(D.carrier : Set (X (m+1)))) := by
    intro x hx
    ext i j
    exact (divergenceCoeff_conductivity hn A₁ hA₁.2 (mem_univ x) i j).trans
      (congrFun (congrFun (hMatch₁ ⟨hx.2,(hPhiSub₁ hx.1).2.1⟩) i) j)
  have hOriginal₂ : EqOn (fun x i j => divergenceCoeff G x i j)
      (fun x i j => LinearizedLocal.coefficient p γ₂ a₂ i j x)
      (W∩(D.carrier : Set (X (m+1)))) := by
    intro x hx
    ext i j
    have hm := hOriginal hx
    have hDiv : divergenceCoeff G x i j=divergenceCoeff g₂ x i j := by
      simp only [divergenceCoeff,chartVolume,hm]
      rfl
    exact hDiv.trans ((divergenceCoeff_conductivity hn A₂ hA₂.2 (mem_univ x) i j).trans
      (congrFun (congrFun (hMatch₂ ⟨hx.2,(hPhiSub₂ (hWT hx.1)).2.2⟩) i) j))
  have hJB := hJBound (hL.of_le (by simp)) (hLi.of_le (by simp)) hLTb
  obtain ⟨hB₂,T,N₁,N₂,hT,hTi,hN₁,hN₂,hSources⟩ :=
    actual_singular_DATA_paired_metric_L2_source_covariance D hp hp2 γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hne₁ hne₂ hData
      L hL hLi hLTb hΓS hΓT hLFix S₁ S₂ J hJB g₁ G hg₁ hG
      hMetricL b₁ b₂ hRep₁ hRep₂ hCoercive₁
  exact ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    P,hCover,hOpen₁,hOpen₂,H₁,H₂,hH₁,hH₂,hSides,Φ,L,
    hΦS,hΦT,hΦ,hΦi,hPhiSub₁,hPhiSub₂,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT,hL,hLi,hLSb,hLTb,hOut₁,hOut₂,hClS,hClT,hClEq,hClInvEq,hLFix,
    hFront₁,hFront₂,hS₁,hS₂,hDis₁,hDis₂,
    Dhat₁,Dhat₂,hDhat₁,hDhat₂,hDCl₁,hDCl₂,hDSub₁,hDSub₂,
    hDExt₁,hDExt₂,hDFront₁,hDFront₂,
    B₁,B₂,C₁,C₂,hC₁,hC₂,hP₁,hP₂,
    W,G,hW,hKW,hWT,hG,hInverse,hOriginal,hΓPhi,hΓW,hOriginal₁,hOriginal₂,hMetricPhi,hMetricL,
    b₁,b₂,hRep₁,hRep₂,hSym₁,hSym₂,hCoercive₁,hB₂,
    J,hJBound,hJGraph,hJTrace,⟨T,N₁,N₂,hT,hTi,hN₁,hN₂,hSources⟩,hJEnergy⟩

end WeightedCalderon.GreenSource
