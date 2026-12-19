module
public import MatrixPhysicalBoundaryForm

/-! The genuine smooth matrix DN operator is independent of the
ellipticity witness used to construct its unique Dirichlet map.
This permits the SAME measured comparison form and actual Poisson
quantization to be joined without identifying unrelated proof witnesses.
Codex AI; actual all-H01 uniqueness and physical trace results reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped Sobolev ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem matrixPhysicalDirichletMap_witness_independent
    (D : SmoothBoundedDomain (n+1))
    (A : Fin (n+1) → Fin (n+1) →
      DerivLp (n+1) ∞ (D.carrier : Set (Space (n+1))))
    {α β : ℝ} (hA : AEUniformlyElliptic A α) (hB : AEUniformlyElliptic A β) :
    matrixPhysicalDirichletMap D A hA=matrixPhysicalDirichletMap D A hB := by
  apply ContinuousLinearMap.ext
  intro F
  exact matrixPhysicalDirichletMap_eq_of_weak_trace D A hA F _
    (matrixPhysicalDirichletMap_trace D A hB F)
    (matrixPhysicalDirichletMap_weak D A hB F)

theorem matrixPhysicalBoundaryForm_witness_independent
    (D : SmoothBoundedDomain (n+1))
    (A : Fin (n+1) → Fin (n+1) →
      DerivLp (n+1) ∞ (D.carrier : Set (Space (n+1))))
    {α β : ℝ} (hA : AEUniformlyElliptic A α) (hB : AEUniformlyElliptic A β) :
    matrixPhysicalBoundaryForm D A hA=matrixPhysicalBoundaryForm D A hB := by
  apply ContinuousLinearMap.ext
  intro F
  apply ContinuousLinearMap.ext
  intro G
  rw [matrixPhysicalBoundaryForm_apply,matrixPhysicalBoundaryForm_apply,
    matrixPhysicalDirichletMap_witness_independent D A hA hB]

end WeightedCalderon.GreenSource
