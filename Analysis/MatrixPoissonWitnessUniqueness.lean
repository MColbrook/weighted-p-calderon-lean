module
public import MatrixPoissonBoundaryUniqueness
public import SmoothMatrixDNConormalReadout

/-! Genuine canonical Poisson representatives and physical conormal outputs
are independent of the ellipticity proof/witness and compact lift with the
same entire physical boundary datum. Actual weak uniqueness proves this;
all closure jets of the smooth representatives are then equal. This binds
all actual asymptotic trials to ONE canonical DN response.
Codex AI; attributed actual native harmonic projection,
physical trace and closure derivative uniqueness are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem matrixBoundaryDirichletState_eq_of_boundary_values_any_ellipticity_witness
    (D : SmoothBoundedDomain (n+1))
    (G : CalderonN.MetricField (n+1)) (hG : CalderonN.SmoothMetric univ G)
    {α β : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (hB : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) β)
    (φ ψ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hBoundary : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (n+1))))) :
    matrixBoundaryDirichletState D G hG hA φ=matrixBoundaryDirichletState D G hG hB ψ := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  have ht := compactBoundaryLift_trace_eq_of_boundary_values D φ ψ hBoundary
  have hφ := nativeMatrixH1HarmonicProjection_unique D A hA
    (compactBoundaryLift D φ) (matrixBoundaryDirichletState D G hG hA φ)
    (matrixBoundaryDirichletState_trace D G hG hA φ)
    (matrixBoundaryDirichletState_weak D G hG hA φ)
  have hψ := nativeMatrixH1HarmonicProjection_unique D A hA
    (compactBoundaryLift D φ) (matrixBoundaryDirichletState D G hG hB ψ)
    ((matrixBoundaryDirichletState_trace D G hG hB ψ).trans ht.symm)
    (matrixBoundaryDirichletState_weak D G hG hB ψ)
  exact hφ.trans hψ.symm

theorem canonicalPoisson_representatives_sameBoundary_all_closure_jets
    (D : SmoothBoundedDomain (n+1))
    (G : CalderonN.MetricField (n+1)) (hG : CalderonN.SmoothMetric univ G)
    {α β : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (hB : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) β)
    (φ₁ φ₂ ψ₁ ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens (Space (n+1))),ℝ))
    (h₁ : compactBoundaryLift D ψ₁=matrixBoundaryDirichletState D G hG hA φ₁)
    (h₂ : compactBoundaryLift D ψ₂=matrixBoundaryDirichletState D G hG hB φ₂)
    (hBoundary : EqOn φ₁.toFun φ₂.toFun (frontier (D.carrier : Set (Space (n+1))))) :
    ∀ k,EqOn (iteratedFDeriv ℝ k ψ₁.toFun) (iteratedFDeriv ℝ k ψ₂.toFun)
      (closure (D.carrier : Set (Space (n+1)))) :=
  compactBoundaryLift_eq_implies_all_classical_closure_jets D ψ₁ ψ₂
    ((h₁.trans (matrixBoundaryDirichletState_eq_of_boundary_values_any_ellipticity_witness
      D G hG hA hB φ₁ φ₂ hBoundary)).trans h₂.symm)

end WeightedCalderon.GreenSource
