module

public import SupportedGaussGreen
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.MeasureClass
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! True smooth ambient boundary probes separate the original intrinsic
normal flux pointwise. The proof uses the actual Hausdorff surface measure,
its proved chart measure class, and the real smooth-test fundamental lemma.
The continuous-boundary AE-to-pointwise proof is reused from PDEAtlas Team,
Apache-2.0, immutable pin 5667695a5658fd715b2b0066e961f33fe056b258,
PDE/Spaces/Sobolev/Boundary/Trace/C1/PointwiseBoundary.lean, theorem
`eqOn_frontier_of_ae_eq` (lines 36--60). Only that proof is selected; its
hypotheses and mathematical argument are preserved in the named adapted
lemma below. No surface-support or pointwise-equality certificate is assumed.
New assembly and namespace adaptation: Codex AI. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open SobolevSpace.Trace.C1 SobolevSpace.Boundary
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {Ω : Set (Space (m+1))}

/-- Attributed chart/measure-class proof of pointwise equality of continuous
boundary representatives from actual surface AE equality. -/
 theorem continuous_boundary_eqOn_of_ae_eq [H : C1ExtensionAtlas (m+1) Ω]
    {f g : Space (m+1) → ℝ}
    (hf : ContinuousOn f (frontier Ω)) (hg : ContinuousOn g (frontier Ω))
    (hfg : f =ᵐ[surfaceMeasure Ω] g) : EqOn f g (frontier Ω) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (frontier_subset_iUnion_chart_source hx)
  obtain ⟨y,hy,rfl⟩ :=
    (image_chartBoundaryParametrization i).symm ▸ (show x ∈
      (H.chart i).source ∩ frontier Ω from ⟨hi,hx⟩)
  have hmap := contDiff_chartBoundaryParametrization (Ω := Ω) i
  have hmem : MapsTo (chartBoundaryParametrization (Ω := Ω) i)
      (chartBoundaryParameterDomain (Ω := Ω) i) (frontier Ω) := by
    intro z hz
    have hzimage := (image_chartBoundaryParametrization i).subset ⟨z,hz,rfl⟩
    exact hzimage.2
  have hae := (chartBoundaryReferenceMeasure_absolutelyContinuous_surfaceMeasure
    (Ω := Ω) i).ae_eq hfg
  have hpull := ae_of_ae_map hmap.continuous.measurable.aemeasurable hae
  exact Measure.eqOn_open_of_ae_eq hpull (isOpen_chartBoundaryParameterDomain i)
    (hf.comp hmap.continuous.continuousOn hmem)
    (hg.comp hmap.continuous.continuousOn hmem) hy

 theorem normalFlux_eq_zero_of_all_smooth_tests
    (D : SmoothBoundedDomain (m+1)) (V : Space (m+1) → Space (m+1))
    (hV : ContDiff ℝ ∞ V)
    (htest : letI := D.geometricAtlas
      ∀ H : Space (m+1) → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
        (∫ x, H x * normalFlux (Ω := D.carrier) V x ∂surfaceMeasure D.carrier) = 0) :
    letI := D.geometricAtlas
    EqOn (normalFlux (Ω := D.carrier) V) (fun _ ↦ 0) (frontier (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  have hi := integrable_normalFlux (Ω := D.carrier) hV.continuous.continuousOn
  have hae : normalFlux (Ω := D.carrier) V =ᵐ[surfaceMeasure D.carrier] (fun _ ↦ 0) :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
      (fun H hH hHc ↦ by simpa only [smul_eq_mul] using htest H hH hHc)
  exact continuous_boundary_eqOn_of_ae_eq
    (continuousOn_normalFlux hV.continuous.continuousOn) continuousOn_const hae

end WeightedCalderon.ConductivityMetric
