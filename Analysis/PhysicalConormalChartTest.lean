module
public import PhysicalConormalChartIntegral
public import PhysicalChartCompactTest
public import ClassicalSymbolCompactPlane

/-! Actual conormal readout against a genuine compact coordinate test, with
the TRUE chart area density. The compact physical test is constructed in
PhysicalChartCompactTest; this bridge identifies its actual Poisson response.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPatch CalderonPatch.BoundaryLayer SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Trace.C1 SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem physicalPoissonComponent_conormal_chart_test
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : GraphSpace.AEUniformlyElliptic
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
    (hχ : tsupport χ.toFun⊆(B.chart j).source)
    (ρ : X n → ℝ)
    (hρV : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      tsupport ρ⊆chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j)
    (hχρ : letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
      ∀ y∈chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j,
        χ.toFun (chartBoundaryParametrization (m := n) (Ω := D.carrier) j y)=ρ y) :
    letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
    physicalSolutionConormalBoundaryPairing D A (W.solution ν) χ=
      ∫ y : X n,(ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y)*
        physicalFamilyConormalTrace D A E
          (fun q : X n × X (n+1) => W.solution q.1 q.2) (ν,y) := by
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) := B
  rw [physicalPoissonComponent_conormal_chart_integral D A hA hUE E B j hParam τ L W ν χ hχ]
  calc
    _ = ∫ y in chartBoundaryParameterDomain (m := n) (Ω := D.carrier) j,
        (ρ y*chartBoundaryJacobian (m := n) (Ω := D.carrier) j y)*
          physicalFamilyConormalTrace D A E
            (fun q : X n × X (n+1) => W.solution q.1 q.2) (ν,y) := by
      apply setIntegral_congr_fun (isOpen_chartBoundaryParameterDomain j).measurableSet
      intro y hy
      dsimp only
      rw [hχρ y hy]
      ring
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hzero : ρ y=0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hρV h))
      simp only [hzero,zero_mul]

end WeightedCalderon.GreenSource
