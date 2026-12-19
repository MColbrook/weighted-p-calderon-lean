module
public import SourcePairedOpenNormalCollars
public import ParametricPhysicalTransitionSmooth
import Mathlib.Tactic

/-! Genuine source-only PHYSICAL smooth transition between paired normal
collars. The actual two shared flows have the SAME frontier foot and SAME time.
Their common parameter homeomorphisms construct the physical map and inverse;
the concrete paired local inverse charts prove BOTH maps C-infinity. The map
fixes the original frontier pointwise and preserves the true physical side.
No physical diffeomorphism, compatibility, smoothness, side or fixed-boundary
certificate is an input. This does NOT assert the metric pullback/isometry
relation: its DATA/jet/gluing argument is a separate obligation.
New Codex AI; attributed actual source/flow/IFT and
Mathlib homeomorphism/local-calculus constructions are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

theorem exists_actual_source_paired_physical_normal_diffeomorphism
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (U : Set (X (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (X (m+1))) ⊆ U) :
    ∃ (V₁ V₂ : Set (X (m+1))) (H : V₁ ≃ₜ V₂),
      IsOpen V₁ ∧ IsOpen V₂ ∧
      frontier (D.carrier : Set (X (m+1))) ⊆ V₁ ∧
      frontier (D.carrier : Set (X (m+1))) ⊆ V₂ ∧ V₁⊆U ∧ V₂⊆U ∧
      ContDiffOn ℝ ∞ (physicalCollarTransition H) V₁ ∧
      ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V₂ ∧
      EqOn (physicalCollarTransition H) id (frontier (D.carrier : Set (X (m+1)))) ∧
      EqOn (physicalCollarTransition H.symm) id (frontier (D.carrier : Set (X (m+1)))) ∧
      (∀ z∈V₁,physicalCollarTransition H z∈(D.carrier : Set (X (m+1))) ↔
        z∈(D.carrier : Set (X (m+1)))) ∧
      (∀ z∈V₁,physicalCollarTransition H.symm (physicalCollarTransition H z)=z) ∧
      (∀ z∈V₂,physicalCollarTransition H (physicalCollarTransition H.symm z)=z) ∧
      ∃ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (X (m+1))))
        (he : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => B.chart i z))
        (hs : ∀ i : Fin B.N,ContDiff ℝ ∞ (fun z => (B.chart i).symm z))
        (r₁ r₂ : ℝ)
        (F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)) (δ : ℝ),
        0<r₁ ∧ 0<r₂ ∧ 0<δ ∧
        GeodesicFlowOn (fun _ => g₁)
          (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r₁ F₁ ∧
        GeodesicFlowOn (fun _ => g₂)
          (({0} : Set ℝ) ×ˢ frontier (D.carrier : Set (X (m+1)))) r₂ F₂ ∧
        let E₁ := sourceBoundarySharedNormalEndpoint (A := B) F₁ g₁
        let E₂ := sourceBoundarySharedNormalEndpoint (A := B) F₂ g₂
        let V := (univ : Set (frontier (D.carrier : Set (X (m+1))))) ×ˢ Ioo (-δ) δ
        V₁=E₁ '' V ∧ V₂=E₂ '' V ∧
        ∀ q∈V,physicalCollarTransition H (E₁ q)=E₂ q ∧
          physicalCollarTransition H.symm (E₂ q)=E₁ q := by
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
  refine ⟨E₁ '' V,E₂ '' V,H,hOpen₁,hOpen₂,hΓ₁,hΓ₂,?_,?_,hSmooth₁,hSmooth₂,hFix,?_,?_,
    (fun z hz => physicalCollarTransition_left_inverse H hz),
    (fun z hz => physicalCollarTransition_left_inverse H.symm hz),
    B,he,hs,r₁,r₂,F₁,F₂,δ,hr₁,hr₂,hδ,hF₁,hF₂,rfl,rfl,?_⟩
  · rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).1
  · rintro z ⟨q,hq,rfl⟩
    exact (hAll q hq).2.1
  · intro x hx
    have hh := physicalCollarTransition_left_inverse H (hΓ₁ hx)
    rw [hFix hx] at hh
    exact hh
  · rintro z ⟨q,hq,rfl⟩
    rw [hPoint₁ (⟨q,hq⟩ : V)]
    obtain ⟨_,_,hs₁,hs₂,_,_⟩ := hAll q hq
    exact hs₂.trans hs₁.symm
  · intro q hq
    exact ⟨hPoint₁ (⟨q,hq⟩ : V),hPoint₂ (⟨q,hq⟩ : V)⟩

end WeightedCalderon.GreenSource
