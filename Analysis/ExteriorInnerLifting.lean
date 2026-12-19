module
public import SharedPhysicalBoundaryTrace
public import PartialDirichletSobolevSpace

/-! Bounded inner lifting into the ENTIRE outer-zero-trace exterior H1 space.
The input boundary datum is the genuine physical H^(1/2)(frontier D) graph.
Its existing actual interior lift is extended globally by the actual C1
operator, restricted to O and multiplied by one fixed smooth cutoff.
The proved two-sided geometric trace compatibility gives a right inverse.
No trace/lift compatibility certificate is assumed.
Codex AI; actual PDEAtlas extension/trace and the
project's attributed physical Hilbert lifting are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open WeightedCalderon.WeakProblem
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

theorem scalarMultiplier_mem_partialDirichlet
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S)
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) :
    compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc u ∈ partialDirichletH1 O S := by
  apply (mem_partialDirichletH1_iff O S _).mpr
  rw [trace_scalarMultiplier]
  have hp := compactMeasureMultiplier_apply_ae (surfaceMeasure (O : Set (ℝ^(m+1))))
    χ hχ.continuous hχc (trace (m := m) (Ω := (O : Set (ℝ^(m+1)))) u)
  have hpS := ae_restrict_of_ae (s := S) hp
  have hxS : ∀ᵐ x ∂(surfaceMeasure (O : Set (ℝ^(m+1)))).restrict S,x ∈ S :=
    ae_restrict_mem hS
  filter_upwards [hpS,hxS] with x hpx hx
  rw [hpx,hχzero hx,zero_mul]

def boundaryLiftGlobal (D : SmoothBoundedDomain (m+1)) :
    BoundaryData D 2 →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))) :=
  letI := D.geometricAtlas
  (SobolevSpace.Extension.C1.extensionCLM (Ω := (D.carrier : Set (ℝ^(m+1))))).comp
    (physicalHilbertLifting D)

def rawExteriorInnerLift
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))) :=
  (compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc).comp
    ((restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))).comp
      (boundaryLiftGlobal D))

def exteriorInnerTrace
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) :
    partialDirichletH1 O S →L[ℝ] BoundaryData D 2 :=
  (innerFractionalTrace D O).comp (partialDirichletH1 O S).subtypeL

def exteriorInnerLift
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S) :
    BoundaryData D 2 →L[ℝ] partialDirichletH1 O S :=
  ContinuousLinearMap.codRestrict (rawExteriorInnerLift D O χ hχ hχc)
    (partialDirichletH1 O S) (fun F =>
      scalarMultiplier_mem_partialDirichlet O S hS χ hχ hχc hχzero
        (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
          (boundaryLiftGlobal D F)))

theorem innerFractionalTrace_globalLift
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (F : BoundaryData D 2) :
    innerFractionalTrace D O
      (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
        (boundaryLiftGlobal D F)) = F := by
  apply physicalBoundaryValueTwo_injective D
  rw [physicalValue_innerFractionalTrace D O hΓO,sharedSurfaceTrace_global D O hΓO]
  letI := D.geometricAtlas
  change physicalTraceTwo D
    (restrictCLM D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set (ℝ^(m+1))))
      (SobolevSpace.Extension.C1.extensionCLM (Ω := (D.carrier : Set (ℝ^(m+1))))
        (physicalHilbertLifting D F))) = _
  rw [restrict_C1Extension_eq,physicalTraceTwo_lifting]

theorem exteriorInnerTrace_innerLift
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))
    (F : BoundaryData D 2) :
    exteriorInnerTrace D O S (exteriorInnerLift D O S hS χ hχ hχc hχzero F) = F := by
  change innerFractionalTrace D O
    (compactScalarSobolevMultiplier O (2 : ENNReal) χ hχ hχc
      (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
        (boundaryLiftGlobal D F))) = F
  rw [innerFractionalTrace_cutoff_one D O hΓO χ hχ hχc hχone,
    innerFractionalTrace_globalLift D O hΓO]

theorem exteriorInnerTrace_comp_innerLift
    (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
    (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχzero : EqOn χ (fun _ => 0) S)
    (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1))))) :
    (exteriorInnerTrace D O S).comp (exteriorInnerLift D O S hS χ hχ hχc hχzero) =
      ContinuousLinearMap.id ℝ (BoundaryData D 2) := by
  apply ContinuousLinearMap.ext
  exact exteriorInnerTrace_innerLift D O hΓO S hS χ hχ hχc hχzero hχone

end WeightedCalderon.PhysicalExterior
