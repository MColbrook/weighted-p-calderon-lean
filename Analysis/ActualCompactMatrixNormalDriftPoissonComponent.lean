module
public import DomainRestrictedMatrixPoisson
public import PhysicalPoissonComponent
public import PoissonCorrectionClosedProductSmoothness
public import PhysicalMatrixPoissonResponseSmoothness

/-! Actual compact smooth general-domain Poisson component, constructed for
EVERY jointly smooth compact trial. In particular the uncut simple plane is
admissible; no parametrix, conormal or derivative certificate is assumed.
Codex AI; the attributed true native zero-Dirichlet
inverse, all-order closure regularity and physical normal trace are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.DistributionRegularity
open SobolevSpace.GraphSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

theorem exists_actual_compact_matrix_normal_drift_poisson_component
    (D : SmoothBoundedDomain (n+1))
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α : ℝ} (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (hPoint : ∀ x∈(D.carrier : Set (Space (n+1))),MatrixEllipticLowerBound (A x) α)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (hG : SmoothMetric E.source (pullbackMetric (matrixPrincipalMetric A) E))
    (hN : HasNormalMetricBlock 0 (pullbackMetric (matrixPrincipalMetric A) E) E.source)
    (τ : X n × X (n+1) → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (K : Set (X (n+1))) (hK : IsCompact K)
    (hSupp : ∀ ν x,x∉K → τ (ν,x)=0) (L : ℂ →L[ℝ] ℝ) :
    Nonempty (PhysicalPoissonComponent D A hA hUE E τ L) := by
  let t := fun q : X n × X (n+1) => L (τ q)
  have ht : ContDiff ℝ ∞ t := L.contDiff.comp hτ
  have ht0 : ∀ ν x,x∉K → t (ν,x)=0 := by
    intro ν x hx
    simp only [t,hSupp ν x hx,map_zero]
  obtain ⟨C,hC,hSolve⟩ := exists_actual_parametric_matrix_poisson_family_on_domain
    (P := X n) D A hA hUE hPoint univ isOpen_univ (subset_univ _)
  obtain ⟨v,ψ,hv,hψ,hState,hFront,hPDE,hJets,_hBounds⟩ := hSolve t ht K hK ht0
  have hRel := poissonCorrection_closed_product_joint_smooth D t ht v ψ hψ (hJets 0)
  exact ⟨{
    correction := v
    lifting := compactParametricBoundaryTest t ht K hK ht0
    solution := ψ
    correction_smooth := fun ν => ⟨(hv ν).1,(hv ν).2.1⟩
    lifting_eq := fun _ _ => rfl
    solution_eq := hψ
    canonical := hState
    frontier_eq := hFront
    harmonic := hPDE
    closure_jets := hJets
    correction_relative_smooth := hRel
    correction_conormal_smooth := physicalFamilyConormalTrace_matrix_contDiffOn_closure
      D A hA E hE hEi hSide hG hN (fun q => v q.1 q.2) hRel (fun ν => (hv ν).1)
  }⟩

end WeightedCalderon.GreenSource
