module
public import PhysicalDNLayerEnergyApproximation

/-! The SAME actual physical DN map/form is independent of the chosen
valid numerical coercivity witness. Actual all-H10 weak uniqueness and
actual physical trace prove equality of the H1 Dirichlet maps, hence
of the bounded H1/2 forms. This prevents silently identifying separately
chosen ellipticity constants in source/kernel and trial constructions.
New Codex AI; actual source/trace/uniqueness
foundations and Mathlib CLM equality retain attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance matrixFloorDimension : Fact (0 < m+1) := ⟨by omega⟩
local instance matrixFloorExponent : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem matrixPhysicalDirichletMap_independent_coercivity
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α β : ℝ} (hA : AEUniformlyElliptic A α) (hB : AEUniformlyElliptic A β) :
    matrixPhysicalDirichletMap D A hA=matrixPhysicalDirichletMap D A hB := by
  apply ContinuousLinearMap.ext
  intro F
  exact matrixPhysicalDirichletMap_eq_of_weak_trace D A hA F
    (matrixPhysicalDirichletMap D A hB F)
    (matrixPhysicalDirichletMap_trace D A hB F)
    (matrixPhysicalDirichletMap_weak D A hB F)

theorem matrixPhysicalBoundaryForm_independent_coercivity
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α β : ℝ} (hA : AEUniformlyElliptic A α) (hB : AEUniformlyElliptic A β) :
    matrixPhysicalBoundaryForm D A hA=matrixPhysicalBoundaryForm D A hB := by
  dsimp only [matrixPhysicalBoundaryForm]
  rw [matrixPhysicalDirichletMap_independent_coercivity D A hA hB]

theorem physicalComplexMatrixDN_independent_coercivity
    (D : SmoothBoundedDomain (m+1)) (A : CalderonN.MetricField (m+1))
    (hA : CalderonN.SmoothMetric univ A) {α β : ℝ}
    (hEllA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (hEllB : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (Space (m+1))),ℂ)) :
    physicalComplexMatrixDN D A hA hEllA φ=physicalComplexMatrixDN D A hA hEllB φ := by
  dsimp only [physicalComplexMatrixDN]
  rw [matrixPhysicalBoundaryForm_independent_coercivity D _ hEllA hEllB]

end WeightedCalderon.GreenSource
