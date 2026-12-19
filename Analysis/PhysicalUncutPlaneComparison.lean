module
public import ActualCompactPhysicalPoissonComponent
public import ActualSimplePhysicalPlaneDN
public import CanonicalMatrixConormalUniqueness
public import ActualFrequencyCutoffAmplitude

/-! The actual uncut compact-plane solve and the actual transported cutoff
solve have identical physical conormal on every exterior frequency. True
whole-frontier weak uniqueness proves this; no response equality certificate
is assumed. Codex AI; attributed canonical native
state and entire-closure conormal uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physicalPoissonComponent_same_frontier_conormal
    (D : SmoothBoundedDomain (n+1)) (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    {α β : ℝ}
    (hUE : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) α)
    (hUE' : SobolevSpace.GraphSpace.AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D A hA 1)) β)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (τ σ : X n × X (n+1) → ℂ) (L : ℂ →L[ℝ] ℝ)
    (W : PhysicalPoissonComponent D A hA hUE E τ L)
    (Z : PhysicalPoissonComponent D A hA hUE' E σ L)
    (ν : X n)
    (hBoundary : ∀ x∈frontier (D.carrier : Set (X (n+1))),τ (ν,x)=σ (ν,x)) :
    letI := D.geometricAtlas
    EqOn (SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux A (W.solution ν).toFun))
      (SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux A (Z.solution ν).toFun))
      (frontier (D.carrier : Set (X (n+1)))) := by
  have hLift : EqOn (W.lifting ν).toFun (Z.lifting ν).toFun
      (frontier (D.carrier : Set (X (n+1)))) := by
    intro x hx
    change W.lifting ν x=Z.lifting ν x
    rw [W.lifting_eq,Z.lifting_eq,hBoundary x hx]
  have hState := (W.canonical ν).trans
    ((matrixBoundaryDirichletState_eq_of_boundary_values_any_ellipticity_witness
      D A hA hUE hUE' (W.lifting ν) (Z.lifting ν) hLift).trans (Z.canonical ν).symm)
  exact compactBoundaryLift_eq_implies_physicalConormal_eq_on_frontier D A _ _ hState

theorem physicalSimplePlaneLift_frequency_cutoff_zero
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (χ : ContDiffBump (0:X n)) (ζ : X n → ℂ) (η : ℝ → ℝ)
    (ν : X n) (hν : χ.rOut≤‖ν‖) :
    ∀ x,physicalSimplePlaneLift E (frequencyCutoffAmplitude χ ζ) η 1 (ν,x)=
      physicalSimplePlaneLift E (fun q : X n × X n => ζ q.2) η 1 (ν,x) := by
  have hχ : χ ν=0 := χ.zero_of_le_dist (by simpa only [dist_zero_right] using hν)
  intro x
  unfold physicalSimplePlaneLift
  congr 1
  funext z
  simp only [nativeSimplePlaneLift,frequencyCutoffAmplitude,hχ,sub_zero,
    Complex.ofReal_one,one_mul]

end WeightedCalderon.GreenSource
