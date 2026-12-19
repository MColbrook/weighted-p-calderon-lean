module
public import MatrixPhysicalBoundaryForm
public import ParametricMatrixBoundaryForcing

/-! Actual canonical matrix Poisson states depend only on the entire physical
boundary datum. Actual smooth representatives of the same H1 graph have ALL
classical jets equal through the genuine closure. This identifies different
finite layer orders and scaled physical trials with ONE actual DN response,
rather than choosing an unrelated response at each truncation order.
Codex AI; attributed physical trace, actual harmonic
projection uniqueness and Mathlib smooth density/closure germs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open SobolevSpace.Trace.C1 SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Topology Distributions ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : Fact (0 < n+1) := ⟨by omega⟩

theorem compactBoundaryLift_trace_eq_of_boundary_values
    (D : SmoothBoundedDomain (n+1))
    (φ ψ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hBoundary : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (n+1))))) :
    physicalTraceTwo D (compactBoundaryLift D φ)=
      physicalTraceTwo D (compactBoundaryLift D ψ) := by
  letI := D.geometricAtlas
  let Φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction n := ⟨φ,subset_univ _⟩
  let Ψ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction n := ⟨ψ,subset_univ _⟩
  have hφ : compactBoundaryLift D φ=globalTestFunctionToDomainW1pLinear
      (Ω := (D.carrier : Set (Space (n+1)))) (2 : ENNReal) Φ := by
    rw [globalTestFunctionToDomainW1pLinear_eq_mk]
    rfl
  have hψ : compactBoundaryLift D ψ=globalTestFunctionToDomainW1pLinear
      (Ω := (D.carrier : Set (Space (n+1)))) (2 : ENNReal) Ψ := by
    rw [globalTestFunctionToDomainW1pLinear_eq_mk]
    rfl
  rw [hφ,hψ,physicalTraceTwo_classical,physicalTraceTwo_classical]
  apply Lp.ext
  have hF : ∀ᵐ x∂surfaceMeasure (D.carrier : Set (Space (n+1))),
      x∈frontier (D.carrier : Set (Space (n+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [globalTestFunctionBoundaryLpLinear_apply_ae (2 : ENNReal) Φ,
    globalTestFunctionBoundaryLpLinear_apply_ae (2 : ENNReal) Ψ,hF] with x hx hy hxF
  exact hx.trans ((hBoundary hxF).trans hy.symm)

theorem matrixBoundaryDirichletState_eq_of_boundary_values
    (D : SmoothBoundedDomain (n+1))
    (G : CalderonN.MetricField (n+1)) (hG : CalderonN.SmoothMetric univ G)
    {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (φ ψ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hBoundary : EqOn φ.toFun ψ.toFun (frontier (D.carrier : Set (Space (n+1))))) :
    matrixBoundaryDirichletState D G hG hA φ=matrixBoundaryDirichletState D G hG hA ψ := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  have ht := compactBoundaryLift_trace_eq_of_boundary_values D φ ψ hBoundary
  have hφ := nativeMatrixH1HarmonicProjection_unique D A hA
    (compactBoundaryLift D φ) (matrixBoundaryDirichletState D G hG hA φ)
    (matrixBoundaryDirichletState_trace D G hG hA φ)
    (matrixBoundaryDirichletState_weak D G hG hA φ)
  have hψ := nativeMatrixH1HarmonicProjection_unique D A hA
    (compactBoundaryLift D φ) (matrixBoundaryDirichletState D G hG hA ψ)
    ((matrixBoundaryDirichletState_trace D G hG hA ψ).trans ht.symm)
    (matrixBoundaryDirichletState_weak D G hG hA ψ)
  exact hφ.trans hψ.symm

theorem compactBoundaryLift_eq_implies_all_classical_closure_jets
    (D : SmoothBoundedDomain (n+1))
    (φ ψ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hState : compactBoundaryLift D φ=compactBoundaryLift D ψ) :
    ∀ k,EqOn (iteratedFDeriv ℝ k φ.toFun) (iteratedFDeriv ℝ k ψ.toFun)
      (closure (D.carrier : Set (Space (n+1)))) := by
  have hAE : φ.toFun=ᵐ[SobolevSpace.domainMeasure (n+1)
      (D.carrier : Set (Space (n+1)))] ψ.toFun := by
    have hl := compactBoundaryLift_base_ae D φ
    have hr := compactBoundaryLift_base_ae D ψ
    rw [hState] at hl
    exact hl.symm.trans hr
  have hValues : EqOn φ.toFun ψ.toFun (D.carrier : Set (Space (n+1))) :=
    Measure.eqOn_open_of_ae_eq hAE D.carrier.isOpen
      φ.contDiff.continuous.continuousOn ψ.contDiff.continuous.continuousOn
  intro k
  have hJets : EqOn (iteratedFDeriv ℝ k φ.toFun) (iteratedFDeriv ℝ k ψ.toFun)
      (D.carrier : Set (Space (n+1))) := by
    intro x hx
    have he : φ.toFun=ᶠ[nhds x] ψ.toFun :=
      Filter.mem_of_superset (D.carrier.isOpen.mem_nhds hx) hValues
    exact (he.iteratedFDeriv ℝ k).eq_of_nhds
  exact closure_minimal hJets (isClosed_eq
    (φ.contDiff.continuous_iteratedFDeriv (by simp))
    (ψ.contDiff.continuous_iteratedFDeriv (by simp)))

end WeightedCalderon.GreenSource
