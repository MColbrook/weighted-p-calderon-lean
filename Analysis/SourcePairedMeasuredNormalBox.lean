module
public import PairedPhysicalNormalGeometry
import Mathlib.Tactic

/-! ONE actual common physical normal box and cutoff for TWO GIVEN actual
charts, rather than two newly chosen charts. The real compact-box construction
is the already checked source proof's final geometric step, now exposed so it
can be instantiated for the actual shared-flow collar charts.
Reuse: PairedPhysicalNormalGeometry (Codex AI) and the
attributed Mathlib/PDEAtlas/EllipticPDE/OpenAICalderon box/atlas foundations.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_given_actual_physical_normal_common_box
    (D : SmoothBoundedDomain (m+1))
    (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (i : Fin B.N) (P : Space (m+1)) (hPs : P ∈ (B.chart i).source)
    (hPb : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (Ψ₁ Ψ₂ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hq₁ : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ)) ∈ Ψ₁.source)
    (hq₂ : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ)) ∈ Ψ₂.source) :
    let U := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁ ∩
      @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
    IsOpen U ∧ flatProjection ((B.chart i) P) ∈ U ∧
    ∃ (l r : Fin (m+1) → ℝ) (η : ContDiffBump (0 : ℝ)) (V : Set (Space m)),
      l ≤ r ∧ l 0=0 ∧ η.rOut < r 0 ∧
      MapsTo (WithLp.toLp 2) (Icc l r) (Ψ₁.source ∩ Ψ₂.source) ∧
      MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U ∧
      IsOpen V ∧ flatProjection ((B.chart i) P) ∈ V ∧ V ⊆ U ∧
      (∀ y ∈ V,∀ j : Fin m,l j.succ < y j ∧ y j < r j.succ) ∧
      ∀ K : Set (Space m),K ⊆ V →
        K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' (Ψ₁.source ∩ Ψ₂.source) := by
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := B
  let U₁ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₁
  let U₂ := @physicalLayerParameterCore m (D.carrier : Set (Space (m+1))) B i Ψ₂
  let U := U₁ ∩ U₂
  have hU₁ : IsOpen U₁ := isOpen_physicalLayerParameterCore i Ψ₁
  have hU₂ : IsOpen U₂ := isOpen_physicalLayerParameterCore i Ψ₂
  have hc₁ : flatProjection ((B.chart i) P) ∈ U₁ :=
    physicalLayerParameterCore_contains_center i Ψ₁ P hPs hPb hq₁
  have hc₂ : flatProjection ((B.chart i) P) ∈ U₂ :=
    physicalLayerParameterCore_contains_center i Ψ₂ P hPs hPb hq₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hc : flatProjection ((B.chart i) P) ∈ U := ⟨hc₁,hc₂⟩
  have hq : signedLayerCoordinates (flatProjection ((B.chart i) P),(0 : ℝ))
      ∈ Ψ₁.source ∩ Ψ₂.source := ⟨hc₁.1,hc₂.1⟩
  obtain ⟨l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube⟩ :=
    exists_physical_layer_box_and_cutoff (Ψ₁.open_source.inter Ψ₂.open_source) hU _ hc hq
  exact ⟨hU,hc,l,r,η,V,hlr,hl0,hTop,hBox,hQU,hV,hVc,hVU,hVbox,hTube⟩

end WeightedCalderon.GreenSource
