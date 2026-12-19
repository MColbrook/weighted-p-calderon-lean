module
public import SourcePairedNormalCharts
/-! Swapping a genuine paired source normal chart preserves its
SAME atlas chart, parameter room, frontier foot and time, while
exchanging the actual two metrics and flows. This ordinary record
construction supplies no new geometric or regularity certificate.
Codex AI; accepted actual paired charts reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open CalderonN SobolevSpace Set
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {Ω : Set (X (m+1))} [A : Boundary.C1ExtensionAtlas (m+1) Ω]
variable {g₁ g₂ : MetricField (m+1)}
variable {F₁ F₂ : GeodesicPhase (m+1)→ℝ→GeodesicPhase (m+1)}
variable {x : frontier Ω}

def SourceNormalChartPair.symm
    (C : SourceNormalChartPair g₁ g₂ F₁ F₂ x) :
    SourceNormalChartPair g₂ g₁ F₂ F₁ x where
  chartIndex := C.chartIndex
  e₁ := C.e₂
  e₂ := C.e₁
  S := C.S
  N := C.N
  smooth₁ := C.smooth₂
  smooth₂ := C.smooth₁
  inverse_smooth₁ := C.inverse_smooth₂
  inverse_smooth₂ := C.inverse_smooth₁
  open_S := C.open_S
  source₁ := C.source₂
  source₂ := C.source₁
  open_N := C.open_N
  mem_N := C.mem_N
  chart_domain := C.chart_domain
  coordinate_image := C.coordinate_image
  endpoint₁ := C.endpoint₂
  endpoint₂ := C.endpoint₁
  time_image_open₁ := C.time_image_open₂
  time_image_open₂ := C.time_image_open₁
  face₁ := C.face₂
  face₂ := C.face₁
  normal₁ := C.normal₂
  normal₂ := C.normal₁
  side₁ := C.side₂
  side₂ := C.side₁

end WeightedCalderon.GreenSource
