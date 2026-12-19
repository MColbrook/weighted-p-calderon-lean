module
public import SupportedSmoothExtension
public import SourcePhysicalBoundaryLayerResidual

/-! Actual compact ambient trial functions through a genuine local physical
chart. Compact support in the chart source and actual smooth inverse imply
smooth zero extension and the exact chart readout. This uses no boundary
manifold, extension-smoothness certificate or regularity of an arbitrary
outside representative. New Codex AI proof; retained
Mathlib local smoothness/compactness and accepted support gluing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def physicalChartZeroExtension
    (Ψ : OpenPartialHomeomorph (Space n) (Space n)) (v : Space n → F) : Space n → F :=
  Ψ.target.indicator (v ∘ Ψ.symm)

theorem physicalChartZeroExtension_on_chart
    (Ψ : OpenPartialHomeomorph (Space n) (Space n)) (v : Space n → F)
    {z : Space n} (hz : z∈Ψ.source) : physicalChartZeroExtension Ψ v (Ψ z)=v z := by
  simp only [physicalChartZeroExtension,indicator_of_mem (Ψ.map_source hz),
    Function.comp_apply,Ψ.left_inv hz]

theorem physicalChartZeroExtension_zero_off_image
    (Ψ : OpenPartialHomeomorph (Space n) (Space n)) (v : Space n → F)
    (L : Set (Space n)) (hv0 : ∀ z∉L,v z=0) :
    ∀ x∉Ψ '' L,physicalChartZeroExtension Ψ v x=0 := by
  intro x hx
  by_cases hxt : x∈Ψ.target
  · rw [physicalChartZeroExtension,indicator_of_mem hxt,Function.comp_apply]
    apply hv0
    intro hz
    apply hx
    exact ⟨Ψ.symm x,hz,Ψ.right_inv hxt⟩
  · simp only [physicalChartZeroExtension,indicator_of_notMem hxt]

theorem physicalChartZeroExtension_smooth_compact
    (Ψ : OpenPartialHomeomorph (Space n) (Space n))
    (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (v : Space n → F) (hv : ContDiff ℝ ∞ v)
    (L : Set (Space n)) (hL : IsCompact L) (hLO : L⊆Ψ.source)
    (hv0 : ∀ z∉L,v z=0) :
    ContDiff ℝ ∞ (physicalChartZeroExtension Ψ v) ∧
      HasCompactSupport (physicalChartZeroExtension Ψ v) ∧
      tsupport (physicalChartZeroExtension Ψ v) ⊆ Ψ '' L := by
  have hImg : IsCompact (Ψ '' L) := hL.image_of_continuousOn (Ψ.continuousOn.mono hLO)
  have hImgT : Ψ '' L ⊆ Ψ.target := by
    rintro x ⟨z,hz,rfl⟩
    exact Ψ.map_source (hLO hz)
  have hzero := physicalChartZeroExtension_zero_off_image Ψ v L hv0
  have hLocal : ContDiffOn ℝ ∞ (physicalChartZeroExtension Ψ v) Ψ.target := by
    refine (hv.comp_contDiffOn hΨi).congr ?_
    intro x hx
    exact indicator_of_mem hx (v ∘ Ψ.symm)
  have hs := WeightedCalderon.BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact
    Ψ.target (Ψ '' L) Ψ.open_target hImg hImgT (physicalChartZeroExtension Ψ v) hLocal hzero
  refine ⟨hs.1,hs.2,?_⟩
  apply closure_minimal ?_ hImg.isClosed
  intro x hx
  by_contra hout
  exact hx (hzero x hout)

end WeightedCalderon.GreenSource
