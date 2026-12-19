module
public import SourcePairedPhysicalDiffeomorphism
public import PairedPhysicalNormalSubstrip
public import PhysicalCollarOpenDiffeomorphism
public import PhysicalLocalSubdomainH1Transport
import Mathlib.Tactic
/-! Genuine source-only paired physical exterior H1 identification.
ONE smooth atlas/two actual normal flows/ONE width construct BOTH
negative half-width rooms and their actual physical map. The map
image, source/target, compact closure and true exterior side are
derived from SAME foot/time. ONE actual continuous linear H1
equivalence precedes ALL states and metric energies. No collar,
image, Sobolev graph, energy or global whole-D map certificate.
The actual partial-trace and coupled source identities remain later.
Codex AI; attributed actual source paired
collar proof and the genuine Sobolev/Jacobian transport are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem MeasureTheory
open scoped ContDiff Sobolev ENNReal Matrix
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_paired_exterior_H1_equivalence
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
      ∃ (Φ L : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
        (T : WkpSpaceOn (m+1) 1 2 L.target ≃L[ℝ] WkpSpaceOn (m+1) 1 2 L.source),
        Φ.source=E₁ '' V ∧ Φ.target=E₂ '' V ∧
        ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
        Φ.source⊆U ∧ Φ.target⊆U ∧
        EqOn Φ id (frontier (D.carrier : Set (X (m+1)))) ∧
        (∀ q∈V,Φ (E₁ q)=E₂ q ∧ Φ.symm (E₂ q)=E₁ q) ∧
        (∀ z∈Φ.source,Φ z∈(D.carrier : Set (X (m+1))) ↔
          z∈(D.carrier : Set (X (m+1)))) ∧
        IsOpen O₁ ∧ IsOpen O₂ ∧
        IsCompact (closure O₁) ∧ IsCompact (closure O₂) ∧
        closure O₁⊆Φ.source ∧ closure O₂⊆Φ.target ∧
        Disjoint O₁ (closure (D.carrier : Set (X (m+1)))) ∧
        Disjoint O₂ (closure (D.carrier : Set (X (m+1)))) ∧
        L.source=O₁ ∧ L.target=O₂ ∧
        ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ L.symm ∧
        EqOn L Φ L.source ∧ EqOn L.symm Φ.symm L.target ∧
        (∀ u : WkpSpaceOn (m+1) 1 2 L.target,
          ((wkpBaseCoordinateCLM (T u) : X (m+1)→ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
            fun x => wkpBaseCoordinateCLM u (Φ x)) ∧
          ((fun x => wkpGradientCLM (T u) x) =ᵐ[SobolevSpace.domainMeasure (m+1) L.source]
            fun x => WithLp.toLp 2 ((coordinateJacobian Φ x)ᵀ *ᵥ
              (fun j => wkpGradientCLM u (Φ x) j)))) ∧
        ∀ (g : MetricField (m+1)) (u v : WkpSpaceOn (m+1) 1 2 L.target),
          (IntegrableOn (physicalH1MetricDirichletDensity g u v) L.target ↔
            IntegrableOn (physicalH1MetricDirichletDensity (pullbackMetric g Φ)
              (T u) (T v)) L.source) ∧
          (∫ x in L.source,physicalH1MetricDirichletDensity (pullbackMetric g Φ)
            (T u) (T v) x) =
            ∫ y in L.target,physicalH1MetricDirichletDensity g u v y := by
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
  refine ⟨B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,
    Φ,L,T,hΦS,hΦT,hΦ,hΦi,?_,?_,?_,?_,?_,
    hO₁,hO₂,hOb₁.isCompact_closure,hOb₂.isCompact_closure,hClPhi₁,hClPhi₂,
    hOut₁,hOut₂,hLS,hLT.trans hImagePhi,hL,hLi,hLΦ,hLiΦ,hGraph,hEnergy⟩
  · rw [hΦS]
    rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).1
  · rw [hΦT]
    rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).2.1
  · intro x hx
    rw [hΦFn]
    exact hFix hx
  · intro q hq
    constructor
    · rw [hΦFn]
      exact hPoint₁ ⟨q,hq⟩
    · rw [hΦiFn]
      exact hPoint₂ ⟨q,hq⟩
  · intro z hz
    rw [hΦS] at hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [hΦFn,hPoint₁ ⟨q,hq⟩]
    exact (hAll q hq).2.2.2.1.trans (hAll q hq).2.2.1.symm

end WeightedCalderon.GreenSource
