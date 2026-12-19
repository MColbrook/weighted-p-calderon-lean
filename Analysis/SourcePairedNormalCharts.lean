module
public import SourceNormalFaceCoordinates
import Mathlib.Tactic

/-! Actual paired local normal charts use the SAME genuine atlas chart, SAME
frontier foot and SAME normal time. Intersecting their real coordinate rooms
gives a common open parameter room; the exact face-coordinate injection proves
the image intersection identity. No covariance or compatibility certificate is
input. Both local charts retain their actual smooth inverse, physical side and
Gauss block. New Codex AI; attributed real source
atlas, shared-flow and inverse-function constructions are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN SobolevSpace
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {Ω : Set (X (m+1))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]

structure SourceNormalChartPair
    (g₁ g₂ : MetricField (m+1))
    (F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1))
    (x : frontier Ω) where
  chartIndex : Fin A.N
  e₁ : OpenPartialHomeomorph (X m × ℝ) (X (m+1))
  e₂ : OpenPartialHomeomorph (X m × ℝ) (X (m+1))
  S : Set (X m × ℝ)
  N : Set (frontier Ω × ℝ)
  smooth₁ : ContDiff ℝ ∞ e₁
  smooth₂ : ContDiff ℝ ∞ e₂
  inverse_smooth₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target
  inverse_smooth₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target
  open_S : IsOpen S
  source₁ : S ⊆ e₁.source
  source₂ : S ⊆ e₂.source
  open_N : IsOpen N
  mem_N : (x,0)∈N
  chart_domain : N ⊆ sourceFrontierChartDomain chartIndex
  coordinate_image : sourceFrontierFaceCoordinates chartIndex '' N=S
  endpoint₁ : ∀ q∈N,sourceBoundarySharedNormalEndpoint F₁ g₁ q=
    e₁ (sourceFrontierFaceCoordinates chartIndex q)
  endpoint₂ : ∀ q∈N,sourceBoundarySharedNormalEndpoint F₂ g₂ q=
    e₂ (sourceFrontierFaceCoordinates chartIndex q)
  time_image_open₁ : ∀ a b : ℝ,
    IsOpen (sourceBoundarySharedNormalEndpoint F₁ g₁ '' (N ∩ {q | q.2∈Ioo a b}))
  time_image_open₂ : ∀ a b : ℝ,
    IsOpen (sourceBoundarySharedNormalEndpoint F₂ g₂ '' (N ∩ {q | q.2∈Ioo a b}))
  face₁ : EqOn (fun y => e₁ (y,0)) (sourceSharedNormalFace chartIndex)
    {y | (y,0)∈e₁.source}
  face₂ : EqOn (fun y => e₂ (y,0)) (sourceSharedNormalFace chartIndex)
    {y | (y,0)∈e₂.source}
  normal₁ : ∀ q∈e₁.source,
    metricPair g₁ (e₁ q) (fderiv ℝ e₁ q (0,1)) (fderiv ℝ e₁ q (0,1))=1 ∧
    ∀ v : X m,metricPair g₁ (e₁ q) (fderiv ℝ e₁ q (0,1)) (fderiv ℝ e₁ q (v,0))=0
  normal₂ : ∀ q∈e₂.source,
    metricPair g₂ (e₂ q) (fderiv ℝ e₂ q (0,1)) (fderiv ℝ e₂ q (0,1))=1 ∧
    ∀ v : X m,metricPair g₂ (e₂ q) (fderiv ℝ e₂ q (0,1)) (fderiv ℝ e₂ q (v,0))=0
  side₁ : ∀ q∈e₁.source,e₁ q∈Ω ↔ 0<q.2
  side₂ : ∀ q∈e₂.source,e₂ q∈Ω ↔ 0<q.2

theorem exists_source_paired_normal_chart
    (i : Fin A.N) (he : ContDiff ℝ ∞ (fun z => A.chart i z))
    (hs : ContDiff ℝ ∞ (fun z => (A.chart i).symm z))
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    {r₁ r₂ : ℝ}
    {F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF₁ : GeodesicFlowOn (fun _ => g₁) (({0} : Set ℝ) ×ˢ frontier Ω) r₁ F₁)
    (hF₂ : GeodesicFlowOn (fun _ => g₂) (({0} : Set ℝ) ×ˢ frontier Ω) r₂ F₂)
    (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (x : frontier Ω) (hxi : (x : X (m+1))∈(A.chart i).source) :
    Nonempty (SourceNormalChartPair g₁ g₂ F₁ F₂ x) := by
  obtain ⟨e₁,S₁,N₁,hG₁,hInv₁,hS₁,hSs₁,_hpS₁,hN₁,hxN₁,hND₁,hImage₁,hEq₁,
    _hImages₁,_hRest₁,hFace₁,hNormal₁,hSide₁⟩ :=
    exists_source_normal_open_image_chart i he hs g₁ hg₁ hF₁ hr₁ x hxi
  obtain ⟨e₂,S₂,N₂,hG₂,hInv₂,hS₂,hSs₂,_hpS₂,hN₂,hxN₂,hND₂,hImage₂,hEq₂,
    _hImages₂,_hRest₂,hFace₂,hNormal₂,hSide₂⟩ :=
    exists_source_normal_open_image_chart i he hs g₂ hg₂ hF₂ hr₂ x hxi
  let C := sourceFrontierFaceCoordinates i
  let S := S₁ ∩ S₂
  let N := N₁ ∩ N₂
  have hImage : C '' N=S := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hImage₁ ▸ mem_image_of_mem C hq.1,hImage₂ ▸ mem_image_of_mem C hq.2⟩
    · intro hp
      obtain ⟨q₁,hq₁,he₁⟩ := (show p∈C '' N₁ from hImage₁.symm ▸ hp.1)
      obtain ⟨q₂,hq₂,he₂⟩ := (show p∈C '' N₂ from hImage₂.symm ▸ hp.2)
      have hq : q₁=q₂ := sourceFrontierFaceCoordinates_injOn i
        (hND₁ hq₁) (hND₂ hq₂) (he₁.trans he₂.symm)
      exact ⟨q₁,⟨hq₁,hq.symm ▸ hq₂⟩,he₁⟩
  have hS : IsOpen S := hS₁.inter hS₂
  have hSs₁' : S ⊆ e₁.source := fun _ hp => hSs₁ hp.1
  have hSs₂' : S ⊆ e₂.source := fun _ hp => hSs₂ hp.2
  have hEq₁' : ∀ q∈N,sourceBoundarySharedNormalEndpoint F₁ g₁ q=e₁ (C q) :=
    fun q hq => hEq₁ q hq.1
  have hEq₂' : ∀ q∈N,sourceBoundarySharedNormalEndpoint F₂ g₂ q=e₂ (C q) :=
    fun q hq => hEq₂ q hq.2
  exact ⟨{
    chartIndex := i
    e₁ := e₁
    e₂ := e₂
    S := S
    N := N
    smooth₁ := hG₁
    smooth₂ := hG₂
    inverse_smooth₁ := hInv₁
    inverse_smooth₂ := hInv₂
    open_S := hS
    source₁ := hSs₁'
    source₂ := hSs₂'
    open_N := hN₁.inter hN₂
    mem_N := ⟨hxN₁,hxN₂⟩
    chart_domain := fun _ hq => hND₁ hq.1
    coordinate_image := hImage
    endpoint₁ := hEq₁'
    endpoint₂ := hEq₂'
    time_image_open₁ := fun a b => isOpen_parametric_chart_time_image
      (sourceBoundarySharedNormalEndpoint F₁ g₁) e₁ C N S hS hSs₁' hImage
      (fun _ => rfl) hEq₁' a b
    time_image_open₂ := fun a b => isOpen_parametric_chart_time_image
      (sourceBoundarySharedNormalEndpoint F₂ g₂) e₂ C N S hS hSs₂' hImage
      (fun _ => rfl) hEq₂' a b
    face₁ := hFace₁
    face₂ := hFace₂
    normal₁ := hNormal₁
    normal₂ := hNormal₂
    side₁ := hSide₁
    side₂ := hSide₂ }⟩

end WeightedCalderon.GreenSource
