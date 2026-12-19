module
public import SourceSharedCovariantNormalJets
public import CovariantPhysicalNormalPaste
import Mathlib.Tactic

/-! ONE actual smooth SPD physical common-exterior pair from genuine TWO-chart
covariant native normal jets of the SAME source shared normal collars.
The actual physical H supplies its real pullback metric and the real
same-foot/time law; inverse-chart tensor reconstruction proves smoothness of
the literal physical piecewise metric. No raw physical-entry jets, desired
smooth pasted metric or local compatibility certificate is supplied.
Original nonlinear DATA-to-these-actual-chart-jets remains explicit.
Assembly: Codex AI; attributed actual source
normal-flow, metric pullback, native-jet and canonical paste proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN SobolevSpace CalderonPatch.BoundaryLayer
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.InterfaceGluing
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
  {Ω : Set (X (m+1))} [A : Boundary.C1ExtensionAtlas (m+1) Ω]
  {V₁ V₂ : Set (X (m+1))}

theorem exists_source_physical_common_exterior_of_covariant_normal_jets
    (hΩ : IsOpen Ω) (H : V₁ ≃ₜ V₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) V₁)
    (hPsi : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V₂)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1))
    {r₁ : ℝ}
    (hFlow₁ : GeodesicFlowOn (fun _ => g₁)
      (({0} : Set ℝ) ×ˢ frontier Ω) r₁ F₁)
    (C : ∀ x : frontier Ω,SourceNormalChartPair g₁ g₂ F₁ F₂ x)
    (δ : ℝ) (hδ : 0 < δ)
    (hImage : sourceBoundarySharedNormalEndpoint F₁ g₁ ''
      ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) ⊆ V₁)
    (hPoint : ∀ r ∈ (univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ,
      physicalCollarTransition H (sourceBoundarySharedNormalEndpoint F₁ g₁ r) =
        sourceBoundarySharedNormalEndpoint F₂ g₂ r)
    (hNative : ∀ x : frontier Ω,∃ O : Set (X m),IsOpen O ∧
      flatProjection ((A.chart (C x).chartIndex) (x : X (m+1))) ∈ O ∧
      (∀ y ∈ O,(y,(0 : ℝ)) ∈ (C x).S) ∧
      ∀ (k : ℕ) (y : X m),y ∈ O →
        iteratedFDerivWithin ℝ k
          (fun q : X m × ℝ => pullbackMetric g₁ (ambientNormalChart (C x).e₁)
            (signedLayerCoordinates q)) (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k
          (fun q : X m × ℝ => pullbackMetric g₂ (ambientNormalChart (C x).e₂)
            (signedLayerCoordinates q)) (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1))) :
    ∃ B₁ B₂ : MetricField (m+1),
      B₁=g₁ ∧ B₂=physicalNormalPaste Ω (pullbackMetric g₂ (physicalCollarTransition H)) g₁ ∧
      SmoothMetric V₁ B₁ ∧ SmoothMetric V₁ B₂ ∧
      EqOn B₂ (pullbackMetric g₂ (physicalCollarTransition H)) (V₁ ∩ Ω) ∧
      EqOn B₁ B₂ (V₁ \ Ω) := by
  classical
  have hg₂V : SmoothMetric V₂ g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono (subset_univ _),fun z _ => hg₂.2 z (mem_univ _)⟩
  have hg₁V : SmoothMetric V₁ g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono (subset_univ _),fun z _ => hg₁.2 z (mem_univ _)⟩
  let A₂ := pullbackMetric g₂ (physicalCollarTransition H)
  have hA₂ : SmoothMetric V₁ A₂ :=
    smoothMetric_physicalCollarTransition_pullback H hV₁ hV₂ hPhi hPsi g₂ hg₂V
  have hG₁ : ContDiffOn ℝ ∞ g₁ V₁ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₁V.1 i j))
  have hG₂ : ContDiffOn ℝ ∞ A₂ V₁ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hA₂.1 i j))
  let M := physicalNormalPaste Ω A₂ g₁
  have hSmooth : ContDiffOn ℝ ∞ M V₁ := by
    intro z hz
    by_cases hzF : z ∈ frontier Ω
    · let x : frontier Ω := ⟨z,hzF⟩
      let p : X m := flatProjection ((A.chart (C x).chartIndex) (x : X (m+1)))
      let e := ambientNormalChart (C x).e₁
      obtain ⟨O,hO,hp,hFace,hJets⟩ := hNative x
      have hpS : (p,(0 : ℝ)) ∈ (C x).S := by
        rw [← (C x).coordinate_image]
        exact ⟨(x,0),(C x).mem_N,rfl⟩
      have hPoint0 : e (signedLayerCoordinates (p,0))=z := by
        rw [ambientNormalChart_apply]
        exact ((C x).endpoint₁ (x,0) (C x).mem_N).symm.trans
          (sourceBoundarySharedNormalEndpoint_rest g₁ hFlow₁ x)
      have he : ContDiff ℝ ∞ e := ambientNormalChart_smooth _ (C x).smooth₁
      have hi : ContDiffOn ℝ ∞ e.symm e.target :=
        ambientNormalChart_inverse_smooth _ (C x).inverse_smooth₁
      let S : Set (X (m+1)) := e.source ∩ e ⁻¹' V₁
      have hS : IsOpen S := e.open_source.inter (hV₁.preimage he.continuous)
      have hpAmbient : signedLayerCoordinates (p,(0 : ℝ)) ∈ e.source := by
        apply (ambientNormalChart_mem_source _ _).mpr
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (C x).source₁ hpS
      have hpRoom : signedLayerCoordinates (p,(0 : ℝ)) ∈ S := by
        refine ⟨hpAmbient,?_⟩
        change e (signedLayerCoordinates (p,0)) ∈ V₁
        rw [hPoint0]
        exact hz
      have hTransfer := source_shared_normal_covariant_native_jets H hV₁ hPhi δ hδ
        (C x) hImage hPoint O hFace hJets
      have hPhysical := contDiffAt_physical_metric_paste_of_covariant_normal_jets
        Ω V₁ hV₁ g₁ A₂ hg₁V hA₂ e he.contDiffOn hi S hS inter_subset_left
        (fun _ hq => hq.2)
        (fun _ hq => ambientNormalChart_side Ω (C x).e₁ (C x).side₁ hq)
        O hO hTransfer p hp hpRoom
      rw [hPoint0] at hPhysical
      exact (contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (fun j =>
        hPhysical i j))).contDiffWithinAt
    · by_cases hzΩ : z ∈ Ω
      · have hGerm : M =ᶠ[𝓝 z] A₂ := by
          filter_upwards [hΩ.mem_nhds hzΩ] with y hy
          exact Set.piecewise_eq_of_mem _ _ _ hy
        exact ((hG₂.contDiffAt (hV₁.mem_nhds hz)).congr_of_eventuallyEq hGerm).contDiffWithinAt
      · have hzCl : z ∉ closure Ω := by
          intro hcl
          apply hzF
          exact ⟨hcl,fun hi => hzΩ (interior_subset hi)⟩
        have hGerm : M =ᶠ[𝓝 z] g₁ := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzCl] with y hy
          exact Set.piecewise_eq_of_notMem _ _ _ (fun hm => hy (subset_closure hm))
        exact ((hG₁.contDiffAt (hV₁.mem_nhds hz)).congr_of_eventuallyEq hGerm).contDiffWithinAt
  refine ⟨g₁,M,rfl,rfl,hg₁V,⟨?_,?_⟩,?_,?_⟩
  · intro i j
    exact contDiffOn_pi.mp (contDiffOn_pi.mp hSmooth i) j
  · intro z hz
    by_cases hzΩ : z ∈ Ω
    · simpa only [M,physicalNormalPaste,Set.piecewise_eq_of_mem _ _ _ hzΩ] using hA₂.2 z hz
    · simpa only [M,physicalNormalPaste,Set.piecewise_eq_of_notMem _ _ _ hzΩ] using hg₁V.2 z hz
  · intro z hz
    exact Set.piecewise_eq_of_mem _ _ _ hz.2
  · intro z hz
    exact (Set.piecewise_eq_of_notMem _ _ _ hz.2).symm

end WeightedCalderon.GreenSource
