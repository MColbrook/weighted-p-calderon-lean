module
public import MatrixPoissonWitnessUniqueness

/-! An actual compact classical representative's physical flux depends only
on its genuine H1 state, including the whole physical frontier. Full true
closure derivative uniqueness proves this without a conormal identification
premise. Codex AI; actual native graph/derivative
uniqueness and intrinsic physical normal readout reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem compactBoundaryLift_eq_implies_classicalFlux_eq_on_closure
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1))
    (φ ψ : 𝓓((⊤ : TopologicalSpace.Opens (Space (n+1))),ℝ))
    (hState : compactBoundaryLift D φ=compactBoundaryLift D ψ) :
    EqOn (classicalSmoothMatrixFlux A φ.toFun) (classicalSmoothMatrixFlux A ψ.toFun)
      (closure (D.carrier : Set (Space (n+1)))) := by
  have H := compactBoundaryLift_eq_implies_all_classical_closure_jets D φ ψ hState
  intro x hx
  have hF : fderiv ℝ φ.toFun x=fderiv ℝ ψ.toFun x := by
    ext v
    have h := congrArg (fun J : ContinuousMultilinearMap ℝ
      (fun _ : Fin 1 => Space (n+1)) ℝ => J (fun _ => v)) (H 1 hx)
    simpa only [iteratedFDeriv_one_apply] using h
  ext i
  change (∑ j:Fin (n+1),A x i j*PDE.partialDeriv j φ.toFun x)=
    ∑ j:Fin (n+1),A x i j*PDE.partialDeriv j ψ.toFun x
  simp only [PDE.partialDeriv,hF]

theorem compactBoundaryLift_eq_implies_physicalConormal_eq_on_frontier
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1))
    (φ ψ : 𝓓((⊤ : TopologicalSpace.Opens (Space (n+1))),ℝ))
    (hState : compactBoundaryLift D φ=compactBoundaryLift D ψ) :
    letI := D.geometricAtlas
    EqOn (SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) (classicalSmoothMatrixFlux A φ.toFun))
      (SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier) (classicalSmoothMatrixFlux A ψ.toFun))
      (frontier (D.carrier : Set (Space (n+1)))) := by
  letI := D.geometricAtlas
  intro x hx
  rw [SobolevSpace.Trace.C1.normalFlux_eq_inner _ hx,
    SobolevSpace.Trace.C1.normalFlux_eq_inner _ hx,
    compactBoundaryLift_eq_implies_classicalFlux_eq_on_closure D A φ ψ hState
      (frontier_subset_closure hx)]

end WeightedCalderon.GreenSource
