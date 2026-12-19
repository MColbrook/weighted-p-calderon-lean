module

public import BoundaryNormalFlux
public import GeometricTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal.DefiningFunction
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal.Flux

/-! The actual original chart outward normal is the intrinsic outward unit
normal for every actual C1 atlas of the original domain. The true chart
height is a nondegenerate local defining function, so the attributed
proved defining-function normal theorem applies. No normal-identification
certificate or preferred coordinate/atlas is assumed.
Author: Codex AI. Reuse: PDEAtlas Team,
Apache-2.0, immutable pin5667695a5658fd715b2b0066e961f33fe056b258,
Normal.DefiningFunction/Flux, unchanged theorem headers and kernel
rechecked in Lean4.35.0; earlier actual chart attribution retained. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Topology Gradient

section GeneralDimension

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)}
variable [atlas : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem actualChartOutwardUnitNormal_eq_intrinsic
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (x : Space n) (hxe : x ∈ e.source) (hxb : x ∈ frontier Ω) :
    actualChartOutwardUnitNormal e i x =
      SobolevSpace.Trace.C1.outwardUnitNormal (Ω := Ω) ⟨x,hxb⟩ := by
  letI : Fact (0 < n) := ⟨Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let L : Space n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ e x)
  have hf : HasFDerivAt (fun y : Space n ↦ e y i) L x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (he.differentiable (by simp) x).hasFDerivAt
  have hL : L ≠ 0 := by
    intro hz
    have hc := actualChartConormal_ne_zero e he hei i x hxe
    apply hc
    change (InnerProductSpace.toDual ℝ (Space n)).symm L = 0
    rw [hz,map_zero]
  have hzero : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → e y i = 0 := by
    filter_upwards [e.open_source.mem_nhds hxe] with y hy hyb
    exact chart_coordinate_zero_at_frontier Ω e he i hside y hy hyb
  have hpos : ∀ᶠ y in 𝓝 x, y ∈ Ω → 0 ≤ e y i := by
    filter_upwards [e.open_source.mem_nhds hxe] with y hy hyΩ
    exact ((hside y hy).mp hyΩ).le
  have hn := SobolevSpace.Trace.C1.outwardUnitNormal_eq_of_defining_function
    (Ω := Ω) hxb hf hL hzero hpos
  exact hn.symm

end GeneralDimension

variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [atlas : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω]

 theorem original_normalFlux_eq_chart
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin (m+1))
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (x : Space (m+1)) (hxe : x ∈ e.source) (hxb : x ∈ frontier Ω)
    (F : Space (m+1) → Space (m+1)) :
    SobolevSpace.Trace.C1.normalFlux (Ω := Ω) F x =
      ⟪F x,actualChartOutwardUnitNormal e i x⟫_ℝ := by
  rw [SobolevSpace.Trace.C1.normalFlux_eq_inner F hxb,
    actualChartOutwardUnitNormal_eq_intrinsic e he hei i hside x hxe hxb]

end WeightedCalderon.ConductivityMetric
