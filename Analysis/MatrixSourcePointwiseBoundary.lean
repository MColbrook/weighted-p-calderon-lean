module
public import SmoothMatrixDirichletClosure
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.PointwiseBoundary

/-! The ACTUAL zero-Dirichlet matrix inverse has pointwise zero boundary values.
The pinned geometric trace-kernel/continuous-representative theorem turns the
genuine H01 graph property into pointwise vanishing on the whole frontier.
Combined with the constructed ambient smooth representative, this supplies a
true strong zero-Dirichlet source correction, rather than a residual certificate.
Codex AI. PDEAtlas Team's attributed actual trace,
chart measure-class/full-support and zero-trace proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set MeasureTheory TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Sobolev ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem H10_continuous_representative_zero_on_frontier {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (v : Space (m+1) → ℝ)
    (hv : ContinuousOn v (closure (D.carrier : Set (Space (m+1)))))
    (hrep : (wkpBaseCoordinateCLM u.val : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] v) :
    ∀ x∈frontier (D.carrier : Set (Space (m+1))),v x=0 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  have H (p : ENNReal) (hp : ENNReal.ofReal (2 : ℝ) = p)
      [Fact (1 ≤ p)]
      (U : Wkp0SpaceOn (m+1) 1 p (D.carrier : Set (Space (m+1))))
      (hU : (wkpBaseCoordinateCLM U.val : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] v) :
      ∀ x∈frontier (D.carrier : Set (Space (m+1))),v x=0 := by
    subst p
    exact (mem_Wkp0_iff_eq_zero_on_frontier_of_continuousOn
      D.carrier.isOpen D.bounded D.hasC1GraphBoundary (2 : ℝ)
      U.val hv hU).mp U.property
  exact H 2 (by norm_num) u hrep

theorem matrixDirichletSource_exists_compact_smooth_zero_boundary_source {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    {α : ℝ} (hA : AEUniformlyElliptic A α)
    (a : Fin (m+1) → Fin (m+1) → Space (m+1) → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hArep : ∀ i j,(A i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] a i j)
    (hElliptic : ∀ x∈(D.carrier : Set (Space (m+1))),
      MatrixEllipticLowerBound (fun i j => a i j x) α)
    (O : Set (Space (m+1))) (hO : IsOpen O)
    (hClosureO : closure (D.carrier : Set (Space (m+1)))⊆O)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    ∃ v : Space (m+1) → ℝ,ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v⊆O ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        (wkpBaseCoordinateCLM
          (matrixDirichletSource (by omega) D.bounded A hA
            (nativeCompactTestSource (D.carrier : Set (Space (m+1))) φ)).val :
              Space (m+1) → ℝ) ∧
      (∀ x∈frontier (D.carrier : Set (Space (m+1))),v x=0) ∧
      ∀ x∈(D.carrier : Set (Space (m+1))),-(CalderonN.Elliptic.Lop a v x)=φ x := by
  obtain ⟨v,hv,hvc,hvO,hrep,hPDE⟩ :=
    matrixDirichletSource_exists_compact_smooth_classical_source
      D A hA a ha hArep hElliptic O hO hClosureO φ
  exact ⟨v,hv,hvc,hvO,hrep,
    H10_continuous_representative_zero_on_frontier D _ v hv.continuous.continuousOn hrep.symm,
    hPDE⟩

end WeightedCalderon.DistributionRegularity
