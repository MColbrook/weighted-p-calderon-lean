module
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Area.Hausdorff
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Geometry

/-! Exact physical surface integration in a genuine finite boundary chart.
Both physical and tangential integrabilities are DERIVED for a continuous
compactly supported field. No area-formula, surface-density or integrability
certificate is supplied. The atlas is actual C1 geometry; no nonlinear
background or boundary regularity conclusion is inferred.
New assembly by Codex AI. The byte-identical pinned
PDEAtlas area/atlas/Hausdorff and Mathlib integration proofs are attributed
in the imports under their Apache-2.0 notices. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
variable [A : Boundary.C1ExtensionAtlas (m+1) Ω]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

 theorem physical_chart_surface_integral_of_compact_support
    (i : Fin A.N) (f : EuclideanSpace ℝ (Fin (m+1)) → F)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (A.chart i).source) :
    Integrable f (surfaceMeasure Ω) ∧
      Integrable (fun y => chartBoundaryJacobian (m := m) (Ω := Ω) i y •
          f (chartBoundaryParametrization (m := m) (Ω := Ω) i y))
        (volume.restrict (chartBoundaryParameterDomain (m := m) (Ω := Ω) i)) ∧
      (∫ x,f x ∂surfaceMeasure Ω)=
        ∫ y in chartBoundaryParameterDomain (m := m) (Ω := Ω) i,
          chartBoundaryJacobian (m := m) (Ω := Ω) i y •
            f (chartBoundaryParametrization (m := m) (Ω := Ω) i y) := by
  letI : IsFiniteMeasure (surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas (Ω := Ω)⟩
  have hi : Integrable f (surfaceMeasure Ω) := hf.integrable_of_hasCompactSupport hc
  have hcont : Continuous (fun y => chartBoundaryJacobian (m := m) (Ω := Ω) i y •
      f (chartBoundaryParametrization (m := m) (Ω := Ω) i y)) :=
    (continuous_chartBoundaryJacobian (m := m) (Ω := Ω) i).smul
      (hf.comp (contDiff_chartBoundaryParametrization (m := m) (Ω := Ω) i).continuous)
  have hb : Bornology.IsBounded (chartBoundaryParameterDomain (m := m) (Ω := Ω) i) :=
    (isometry_flatEmbedding (n := m)).antilipschitzWith.isBounded_preimage
      (A.chart_target_bounded i)
  have hp := (hcont.continuousOn.integrableOn_compact (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) hb.isCompact_closure).mono_set subset_closure
  refine ⟨hi,hp,?_⟩
  calc
    _ = ∫ x in (A.chart i).source,f x ∂surfaceMeasure Ω :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))).symm
    _ = _ := integral_surfaceMeasure_restrict_chartSource i f hf.aestronglyMeasurable

end WeightedCalderon.GreenSource
