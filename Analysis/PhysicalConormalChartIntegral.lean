module
public import ActualNormalDNAtlas
public import ActualSchwartzPhysicalConormal

/-! Exact surface-density transport of the ACTUAL canonical physical conormal
pairing to a genuine normal boundary chart. The true surface area theorem and
Gauss--Green integrability are applied to the SAME constructed Poisson state.
No area, conormal or integrability certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPatch CalderonPatch.BoundaryLayer SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Trace.C1 SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalPoissonComponent_conormal_chart_integral
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))))
    (j : Fin B.N)
    (hParam : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ∀ y : Space n,chartBoundaryParametrization (m := n) (Ω := D.carrier) j y=
        E (signedLayerCoordinates (y,(0:ℝ))))
    (τ : X n × X (n+1) → ℂ) (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E τ L)
    (ν : X n) (χ : 𝓓((⊤ : TopologicalSpace.Opens (X (n+1))),ℝ))
    (hχ : tsupport χ.toFun⊆(B.chart j).source) :
    letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
    physicalSolutionConormalBoundaryPairing D A (W.solution ν) χ=
      ∫ y in chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j,
        chartBoundaryJacobian (m := n) (Ω := D.carrier) j y*
          (χ.toFun (chartBoundaryParametrization (m := n) (Ω := D.carrier) j y)*
            physicalFamilyConormalTrace D A E
              (fun q : X n × X (n+1) => W.solution q.1 q.2) (ν,y)) := by
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := D.geometricAtlas
  let f := fun x : X (n+1) => χ.toFun x*normalFlux (Ω := D.carrier)
    (classicalSmoothMatrixFlux A (W.solution ν).toFun) x
  have hI : Integrable f (surfaceMeasure (D.carrier : Set (Space (n+1)))) :=
    (matrixPhysicalBoundaryForm_actual_classical_conormal D A hA hUE
      (W.lifting ν) (W.solution ν) (W.canonical ν) (W.harmonic ν) χ).1
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  change (∫ x,f x ∂surfaceMeasure (D.carrier : Set (Space (n+1))))=_
  calc
    _ = ∫ x in (B.chart j).source,f x ∂surfaceMeasure (D.carrier : Set (Space (n+1))) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      dsimp only [f]
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hχ hs)),zero_mul]
    _ = ∫ y in chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j,
        chartBoundaryJacobian (m := n) (Ω := D.carrier) j y*
          f (chartBoundaryParametrization (m := n) (Ω := D.carrier) j y) := by
      simpa only [smul_eq_mul] using
        integral_surfaceMeasure_restrict_chartSource j f hI.aestronglyMeasurable.restrict
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only [f,physicalFamilyConormalTrace]
        rw [hParam y]
        rfl)

end WeightedCalderon.GreenSource
