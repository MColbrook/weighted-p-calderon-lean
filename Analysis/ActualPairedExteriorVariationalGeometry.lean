module
public import ActualSourcePairedExteriorH1
public import ActualSelectedNormalEnlargement
public import SelectedExteriorPoincareOnOpen
public import SourcePairedNormalExteriorAtlases
public import PhysicalLocalMapClosureAgreement
public import PhysicalPartialDirichletEquivalence
import Mathlib.Tactic
/-! SOURCE-ONLY paired enlarged domains, full partial-Dirichlet equivalence and genuine Poincare bounds on the SAME selected flows/width.
The SAME source normal flows/atlas/width construct BOTH whole
exterior rooms, true trace atlases and compact outer faces. Actual
closure germs map the faces and fix the shared inner frontier.
ONE full partial-H1 equivalence, true fractional inner trace and
literal metric energy precede ALL states. No supplied collar, face,
trace/Poincare/Sobolev inverse or whole-domain map certificate.
Codex AI; attributed accepted actual source
collar proof, trace kernel, H1 transport and metric calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables MeasureTheory
open scoped ContDiff Sobolev ENNReal Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_paired_exterior_variational_geometry
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1)))⊆U) :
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
  obtain ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    P,hCover,hOpen₁,hOpen₂,hΓ₁,hΓ₂,hAll,H₁,H₂,hH₁,hH₂⟩ :=
    exists_actual_source_paired_open_normal_collars D g₁ g₂ hg₁ hg₂ U hU hΓU
  let Ω : Set (X (m+1)) := D.carrier
  let : Boundary.C1ExtensionAtlas (m+1) Ω := B
  let E₁ := sourceBoundarySharedNormalEndpoint (Ω := Ω) F₁ g₁
  let E₂ := sourceBoundarySharedNormalEndpoint (Ω := Ω) F₂ g₂
  let V : Set (frontier Ω × ℝ) := univ ×ˢ Ioo (-δ) δ
  let H : (E₁ '' V) ≃ₜ (E₂ '' V) := H₁.symm.trans H₂
  have hSymm : H.symm=H₂.symm.trans H₁ := rfl
  have hPoint₁ (q : V) :
      physicalCollarTransition H (E₁ (q : frontier Ω × ℝ))=E₂ (q : frontier Ω × ℝ) := by
    have hh := physicalCollarTransition_same_parameter H₁ H₂ q
    rw [hH₁ q,hH₂ q] at hh
    exact hh
  have hPoint₂ (q : V) :
      physicalCollarTransition H.symm (E₂ (q : frontier Ω × ℝ))=E₁ (q : frontier Ω × ℝ) := by
    rw [hSymm]
    have hh := physicalCollarTransition_same_parameter H₂ H₁ q
    rw [hH₁ q,hH₂ q] at hh
    exact hh
  have hSmooth₁ : ContDiffOn ℝ ∞ (physicalCollarTransition H) (E₁ '' V) := by
    apply physicalCollarTransition_contDiffOn_of_parameter_charts
      (P := X m × ℝ) V E₁ E₂ H₁ H₂ hH₁ hH₂
    intro q
    obtain ⟨x,hqx⟩ := hCover (q : frontier Ω × ℝ) q.property
    let Z := P x
    refine ⟨Z.e₁,Z.e₂,sourceFrontierFaceCoordinates Z.chartIndex,Z.N,hqx,?_,?_,
      Z.endpoint₁,Z.endpoint₂,Z.smooth₂,Z.inverse_smooth₁⟩
    · have hSet : Z.N ∩ V=Z.N ∩ {p : frontier Ω × ℝ | p.2∈Ioo (-δ) δ} := by
        ext p
        simp only [V,mem_inter_iff,mem_prod,mem_univ,true_and]
        rfl
      rw [hSet]
      exact Z.time_image_open₁ (-δ) δ
    · intro p hp
      apply Z.source₁
      rw [←Z.coordinate_image]
      exact mem_image_of_mem _ hp
  have hSmooth₂ : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) (E₂ '' V) := by
    rw [hSymm]
    apply physicalCollarTransition_contDiffOn_of_parameter_charts
      (P := X m × ℝ) V E₂ E₁ H₂ H₁ hH₂ hH₁
    intro q
    obtain ⟨x,hqx⟩ := hCover (q : frontier Ω × ℝ) q.property
    let Z := P x
    refine ⟨Z.e₂,Z.e₁,sourceFrontierFaceCoordinates Z.chartIndex,Z.N,hqx,?_,?_,
      Z.endpoint₂,Z.endpoint₁,Z.smooth₁,Z.inverse_smooth₂⟩
    · have hSet : Z.N ∩ V=Z.N ∩ {p : frontier Ω × ℝ | p.2∈Ioo (-δ) δ} := by
        ext p
        simp only [V,mem_inter_iff,mem_prod,mem_univ,true_and]
        rfl
      rw [hSet]
      exact Z.time_image_open₂ (-δ) δ
    · intro p hp
      apply Z.source₂
      rw [←Z.coordinate_image]
      exact mem_image_of_mem _ hp
  have hFix : EqOn (physicalCollarTransition H) id (frontier Ω) := by
    intro x hx
    let q : V := ⟨(⟨x,hx⟩,0),⟨mem_univ _,by constructor <;> linarith⟩⟩
    have hRest₁ : E₁ (q : frontier Ω × ℝ)=x :=
      sourceBoundarySharedNormalEndpoint_rest g₁ hF₁ q.1.1
    have hRest₂ : E₂ (q : frontier Ω × ℝ)=x :=
      sourceBoundarySharedNormalEndpoint_rest g₂ hF₂ q.1.1
    calc
      _ = physicalCollarTransition H (E₁ (q : frontier Ω × ℝ)) :=
        congrArg (physicalCollarTransition H) hRest₁.symm
      _ = E₂ (q : frontier Ω × ℝ) := hPoint₁ q
      _ = x := hRest₂
  have hΓCompact : IsCompact (frontier Ω) :=
    D.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hΓCompact
  let O₁ := E₁ '' ((univ : Set (frontier Ω))×ˢIoo (-δ/2) 0)
  let O₂ := E₂ '' ((univ : Set (frontier Ω))×ˢIoo (-δ/2) 0)
  obtain ⟨hO₁,hO₂,hK₁,hK₂,hCl₁,hCl₂,hKSub₁,hKSub₂,hOb₁,hOb₂,hOut₁,hOut₂,hImage,hImageInv⟩ :=
    actual_paired_normal_negative_rooms E₁ E₂ δ hδ hOpen₁ hOpen₂ H₁ H₂ hH₁ hH₂ Ω
      (fun q hq => (hAll q hq).2.2.1) (fun q hq => (hAll q hq).2.2.2.1)
  obtain ⟨Φ,hΦS,hΦT,hΦFn,hΦiFn,hΦ,hΦi⟩ :=
    exists_actual_physical_collar_open_partial_homeomorphism H hOpen₁ hOpen₂ hSmooth₁ hSmooth₂
  have hClPhi₁ : closure O₁⊆Φ.source := by
    rw [hΦS]
    exact hCl₁.trans hKSub₁
  have hClPhi₂ : closure O₂⊆Φ.target := by
    rw [hΦT]
    exact hCl₂.trans hKSub₂
  have hImagePhi : Φ '' O₁=O₂ := by
    simpa only [hΦFn] using hImage
  obtain ⟨L,T,hLS,hLT,hLClS,hLClT,hLSb,hLTb,hL,hLi,hLΦ,hLiΦ,hGraph,hEnergy⟩ :=
    exists_actual_whole_subdomain_H1_metric_equiv Φ hΦ hΦi O₁ hO₁ hOb₁ hClPhi₁
  obtain ⟨_hO₁a,_hO₂a,_hSmoothO₁,_hSmoothO₂,_hOb₁a,_hOb₂a,
    hS₁,hS₂,hFront₁,hFront₂,hDis₁,hDis₂,B₁,_he₁,_hs₁,B₂,_he₂,_hs₂⟩ :=
    actual_source_paired_normal_exterior_atlases D B g₁ g₂ hF₁ hF₂ δ hδ
      P hCover hOpen₁ hOpen₂ H₁ H₂ hH₁ hH₂
  let S₁ := range (fun q : frontier Ω => E₁ (q,-δ/2))
  let S₂ := range (fun q : frontier Ω => E₂ (q,-δ/2))
  have hLT₂ : L.target=O₂ := hLT.trans hImagePhi
  have hFrontL₁ : frontier L.source=frontier Ω∪S₁ := by
    rw [hLS]
    exact hFront₁
  have hFrontL₂ : frontier L.target=frontier Ω∪S₂ := by
    rw [hLT₂]
    exact hFront₂
  have hΓS : frontier Ω⊆frontier L.source := by
    rw [hFrontL₁]
    exact subset_union_left
  have hΓT : frontier Ω⊆frontier L.target := by
    rw [hFrontL₂]
    exact subset_union_left
  have hSFront₁ : S₁⊆frontier L.source := by
    rw [hFrontL₁]
    exact subset_union_right
  have hSFront₂ : S₂⊆frontier L.target := by
    rw [hFrontL₂]
    exact subset_union_right
  have hLClEq : EqOn L Φ (closure L.source) :=
    actual_local_physical_map_eq_on_closure Φ hΦ L hL.continuous
      L.source hLSb hLClS hLΦ
  have hLiClEq : EqOn L.symm Φ.symm (closure L.target) :=
    actual_local_physical_map_eq_on_closure Φ.symm hΦi L.symm hLi.continuous
      L.target hLTb hLClT hLiΦ
  have hMapS : MapsTo L S₁ S₂ := by
    rintro z ⟨q,rfl⟩
    have hq : (q,-δ/2)∈V := ⟨mem_univ _,by linarith,by linarith⟩
    have hzCl := frontier_subset_closure (hSFront₁ (mem_range_self q))
    refine ⟨q,?_⟩
    exact ((hLClEq hzCl).trans
      ((congrFun hΦFn _).trans (hPoint₁ ⟨(q,-δ/2),hq⟩))).symm
  have hMapSi : MapsTo L.symm S₂ S₁ := by
    rintro z ⟨q,rfl⟩
    have hq : (q,-δ/2)∈V := ⟨mem_univ _,by linarith,by linarith⟩
    have hzCl := frontier_subset_closure (hSFront₂ (mem_range_self q))
    refine ⟨q,?_⟩
    exact ((hLiClEq hzCl).trans
      ((congrFun hΦiFn _).trans (hPoint₂ ⟨(q,-δ/2),hq⟩))).symm
  have hLFix : EqOn L id (frontier Ω) := by
    intro x hx
    exact (hLClEq (frontier_subset_closure (hΓS hx))).trans
      ((congrFun hΦFn x).trans (hFix hx))
  let B₁L : Boundary.C1ExtensionAtlas (m+1) L.source := hLS.symm ▸ B₁
  let B₂L : Boundary.C1ExtensionAtlas (m+1) L.target := hLT₂.symm ▸ B₂
  letI : Boundary.C1ExtensionAtlas (m+1) L.source := B₁L
  letI : Boundary.C1ExtensionAtlas (m+1) L.target := B₂L
  have hW : IsOpen ((frontier Ω)ᶜ) := isClosed_frontier.isOpen_compl
  have hSW₁ : S₁⊆(frontier Ω)ᶜ :=
    fun x hx hΓx => Set.disjoint_left.mp hDis₁ hx hΓx
  have hSW₂ : S₂⊆(frontier Ω)ᶜ :=
    fun x hx hΓx => Set.disjoint_left.mp hDis₂ hx hΓx
  have hFace₁ : frontier L.source∩(frontier Ω)ᶜ⊆S₁ := by
    rintro x ⟨hx,hxOut⟩
    rw [hFrontL₁] at hx
    exact hx.resolve_left hxOut
  have hFace₂ : frontier L.target∩(frontier Ω)ᶜ⊆S₂ := by
    rintro x ⟨hx,hxOut⟩
    rw [hFrontL₂] at hx
    exact hx.resolve_left hxOut
  obtain ⟨J,hJP,_hJQ,_hJE⟩ := exists_actual_partial_dirichlet_H1_equiv
    hL hLi hLSb hLTb S₁ S₂ hS₁ hS₂ hSFront₁ hSFront₂ hMapS hMapSi
    (frontier Ω)ᶜ (frontier Ω)ᶜ hW hW hSW₁ hSW₂ hFace₁ hFace₂
  have hJWhole (u : partialDirichletH1 ⟨L.target,L.open_target⟩ S₂) :
      (J u : H1SpaceOn (m+1) L.source)=T u.val := by
    rw [hJP u]
    apply WkpSpaceOn.ext_of_base_ae L.open_source
    filter_upwards [boundedW1pPullbackCLM_base_ae
        (hL.of_le (by simp)) (hLi.of_le (by simp)) hLTb u.val,
      (hGraph u.val).1,ae_restrict_mem L.open_source.measurableSet]
        with x hp ht hx
    exact (hp.trans (congrArg (baseRepresentative u.val) (hLΦ hx))).trans ht.symm
  have hPhiSub₁ : Φ.source⊆U := by
    rw [hΦS]
    rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).1
  have hPhiSub₂ : Φ.target⊆U := by
    rw [hΦT]
    rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).2.1
  have hPhiFix : EqOn Φ id (frontier Ω) :=
    fun x hx => (congrFun hΦFn x).trans (hFix hx)
  have hPhiSame : ∀ q∈V,Φ (E₁ q)=E₂ q ∧ Φ.symm (E₂ q)=E₁ q :=
    fun q hq => ⟨(congrFun hΦFn _).trans (hPoint₁ ⟨q,hq⟩),
      (congrFun hΦiFn _).trans (hPoint₂ ⟨q,hq⟩)⟩
  have hPhiSide : ∀ z∈Φ.source,Φ z∈Ω ↔ z∈Ω := by
    intro z hz
    rw [hΦS] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [(hPhiSame q hq).1]
    exact (hAll q hq).2.2.2.1.trans (hAll q hq).2.2.1.symm
  have hOutL₁ : Disjoint L.source (closure Ω) := by
    rw [hLS]
    exact hOut₁
  have hOutL₂ : Disjoint L.target (closure Ω) := by
    rw [hLT₂]
    exact hOut₂
  have hEU₁ : E₁ '' V⊆U := by
    rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).1
  have hEU₂ : E₂ '' V⊆U := by
    rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).2.1
  obtain ⟨Dhat₁,hDhat₁,hDCl₁,hDSub₁,hDExt₁,hDFront₁,_hDK₁,_hDKU₁⟩ :=
    exists_actual_selected_source_normal_enlargement D B g₁ g₂ hF₁ δ hδ
      P hCover hOpen₁ U hEU₁ (fun q hq => (hAll q hq).2.2.1) H₁ hH₁
  obtain ⟨Dhat₂,hDhat₂,hDCl₂,hDSub₂,hDExt₂,hDFront₂,_hDK₂,_hDKU₂⟩ :=
    exists_actual_selected_source_normal_enlargement D B g₂ g₁ hF₂ δ hδ
      (fun x => (P x).symm) hCover hOpen₂ U hEU₂
      (fun q hq => (hAll q hq).2.2.2.1) H₂ hH₂
  obtain ⟨C₁,hC₁,hPoincare₁⟩ :=
    actual_selected_open_normal_partial_poincare D B g₁ g₂ hF₁ δ hδ
      P hCover hOpen₁ (fun q hq => (hAll q hq).2.2.1) H₁ hH₁
      ⟨L.source,L.open_source⟩ hLS B₁L
  obtain ⟨C₂,hC₂,hPoincare₂⟩ :=
    actual_selected_open_normal_partial_poincare D B g₂ g₁ hF₂ δ hδ
      (fun x => (P x).symm) hCover hOpen₂
      (fun q hq => (hAll q hq).2.2.2.1) H₂ hH₂
      ⟨L.target,L.open_target⟩ hLT₂ B₂L
  refine ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    P,hCover,hOpen₁,hOpen₂,H₁,H₂,hH₁,hH₂,
    (fun q hq => ⟨(hAll q hq).2.2.1,(hAll q hq).2.2.2.1⟩),Φ,L,hΦS,hΦT,hΦ,hΦi,hPhiSub₁,hPhiSub₂,hPhiFix,hPhiSame,hPhiSide,
    hLS,hLT₂,hL,hLi,hLSb,hLTb,hOutL₁,hOutL₂,hLClS,hLClT,hLClEq,hLiClEq,hLFix,
    hFrontL₁,hFrontL₂,hS₁,hS₂,hDis₁,hDis₂,
    Dhat₁,Dhat₂,hDhat₁,hDhat₂,hDCl₁,hDCl₂,hDSub₁,hDSub₂,
    hDExt₁.trans hLS.symm,hDExt₂.trans hLT₂.symm,hDFront₁,hDFront₂,
    B₁L,B₂L,C₁,C₂,hC₁,hC₂,hPoincare₁,hPoincare₂,J,?_,?_,?_,?_⟩
  · intro _hL _hLi _hTarget u
    exact hJP u
  · intro u
    rw [hJWhole u]
    exact hGraph u.val
  · intro u
    rw [hJP u]
    exact actual_H1_pullback_inner_fractional_trace D L hL hLi hLTb hΓS hΓT hLFix u.val
  · intro g u v
    rw [hJWhole u,hJWhole v]
    exact hEnergy g u.val v.val

end WeightedCalderon.GreenSource
