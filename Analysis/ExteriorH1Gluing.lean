module
public import ExteriorInnerTraceKernel
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero

/-! Actual global H1 gluing across the original physical interface.
Subtract the constructed physical inner lift from the exterior state;
the difference has true zero trace on BOTH faces and is extended by zero.
Add the same global smooth-cutoff boundary lift and a genuine H01(D)
interior correction. All terms are real Sobolev fields with the actual
weak derivative graph, and both restrictions are proved.
This does not yet assert a physical weak PDE or Green kernel identity.
Codex AI; genuine C1 traces, physical H1/2
lifting and pinned Sobolev zero extension are attributed and reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open WeightedCalderon.WeakProblem
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]

theorem restrict_zeroExtend_H10
    (O : Opens (ℝ^(m+1)))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (O : Set (ℝ^(m+1)))) :
    restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
      (zeroExtendWkp0 O.isOpen.measurableSet u) =
      (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) := by
  apply wkpBaseCoordinateCLM_injective O.isOpen
  apply Lp.ext
  have hr := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (ℝ^(m+1))))
    (zeroExtendWkp0 O.isOpen.measurableSet u) (baseIndex (m+1) 1)
  have hz := zeroExtendWkp0_coordinate_ae_on O.isOpen.measurableSet u
    (baseIndex (m+1) 1)
  simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using hr.trans hz

theorem restrict_zeroExtend_H10_disjoint
    (A O : Opens (ℝ^(m+1)))
    (hAO : Disjoint (A : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (O : Set (ℝ^(m+1)))) :
    restrictCLM A.isOpen.measurableSet (subset_univ (A : Set (ℝ^(m+1))))
      (zeroExtendWkp0 O.isOpen.measurableSet u)=0 := by
  apply wkpBaseCoordinateCLM_injective A.isOpen
  rw [map_zero]
  apply Lp.ext
  have hr := restrictCLM_apply_ae A.isOpen.measurableSet
    (subset_univ (A : Set (ℝ^(m+1))))
    (zeroExtendWkp0 O.isOpen.measurableSet u) (baseIndex (m+1) 1)
  have hz := ae_restrict_of_ae (s := (A : Set (ℝ^(m+1))))
    (zeroExtendWkp0_coordinate_ae_eq_zero O.isOpen.measurableSet u
      (baseIndex (m+1) 1))
  have hmem := ae_restrict_mem (μ := (volume : Measure (ℝ^(m+1)))) A.isOpen.measurableSet
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero ℝ 2 _).symm
  filter_upwards [hr,hz,hmem] with x hrx hzx hx
  have hxO : x∉(O : Set (ℝ^(m+1))) :=
    fun hxO => Set.disjoint_left.mp hAO hx hxO
  simpa only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,Pi.zero_apply] using hrx.trans (hzx hxO)

theorem restrict_compactScalarSobolevMultiplier
    (O : Opens (ℝ^(m+1)))
    (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (u : HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1)))) :
    restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
      (compactScalarSobolevMultiplier (⊤ : Opens (ℝ^(m+1))) 2 χ hχ hχc u) =
    compactScalarSobolevMultiplier O 2 χ hχ hχc
      (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1)))) u) := by
  apply wkpBaseCoordinateCLM_injective O.isOpen
  apply Lp.ext
  have hL := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (ℝ^(m+1))))
    (compactScalarSobolevMultiplier (⊤ : Opens (ℝ^(m+1))) 2 χ hχ hχc u)
    (baseIndex (m+1) 1)
  have hglobal := compactScalarSobolevMultiplier_base_ae
    (⊤ : Opens (ℝ^(m+1))) 2 χ hχ hχc u
  simp only [WeightedCalderon.WeakProblem.domainMeasure,TopologicalSpace.Opens.coe_top,
    Measure.restrict_univ] at hglobal
  have hglobalO := ae_restrict_of_ae (s := (O : Set (ℝ^(m+1)))) hglobal
  have hR := compactScalarSobolevMultiplier_base_ae O 2 χ hχ hχc
    (restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1)))) u)
  have hbase := restrictCLM_apply_ae O.isOpen.measurableSet
    (subset_univ (O : Set (ℝ^(m+1)))) u (baseIndex (m+1) 1)
  filter_upwards [hL,hglobalO,hR,hbase] with x hLx hGx hRx hBx
  simp only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] at hLx hGx hRx hBx ⊢
  exact hLx.trans (hGx.trans ((congrArg (fun t : ℝ => χ x*t) hBx).symm.trans hRx.symm))

variable (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
variable (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
variable (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
variable (hfaces : frontier (O : Set (ℝ^(m+1))) ⊆
  frontier (D.carrier : Set (ℝ^(m+1))) ∪ S)
variable (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
variable (hχzero : EqOn χ (fun _ => 0) S)
variable (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))

def exteriorInnerLiftDefectH10 :
    partialDirichletH1 O S →L[ℝ] Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (O : Set (ℝ^(m+1))) :=
  ContinuousLinearMap.codRestrict
    ((partialDirichletH1 O S).subtypeL.comp
      (exteriorInnerLiftDefect D O S hS χ hχ hχc hχzero))
    (h10SubmoduleOn (n := m+1) (Ω := (O : Set (ℝ^(m+1))))).toSubmodule
    (exteriorInnerLiftDefect_mem_H10 D O hΓO S hS hfaces χ hχ hχc hχzero hχone)

def exteriorGlobalH1Lift :
    partialDirichletH1 O S →L[ℝ] HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))) :=
  (compactScalarSobolevMultiplier (⊤ : Opens (ℝ^(m+1))) 2 χ hχ hχc).comp
    ((boundaryLiftGlobal D).comp (exteriorInnerTrace D O S)) +
  (zeroExtendWkp0 O.isOpen.measurableSet).comp
    (exteriorInnerLiftDefectH10 D O hΓO S hS hfaces χ hχ hχc hχzero hχone)

theorem exteriorGlobalH1Lift_restrict_exterior (u : partialDirichletH1 O S) :
    restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
      (exteriorGlobalH1Lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone u) =
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) := by
  change restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
    (compactScalarSobolevMultiplier (⊤ : Opens (ℝ^(m+1))) 2 χ hχ hχc
      (boundaryLiftGlobal D (exteriorInnerTrace D O S u)) +
    zeroExtendWkp0 O.isOpen.measurableSet
      (exteriorInnerLiftDefectH10 D O hΓO S hS hfaces χ hχ hχc hχzero hχone u)) = _
  rw [map_add,restrict_zeroExtend_H10,restrict_compactScalarSobolevMultiplier]
  change
    rawExteriorInnerLift D O χ hχ hχc (exteriorInnerTrace D O S u) +
    ((u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) -
      rawExteriorInnerLift D O χ hχ hχc (exteriorInnerTrace D O S u)) =
      (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))
  abel

theorem exteriorGlobalH1Lift_restrict_interior
    (hDO : Disjoint (D.carrier : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))))
    (u : partialDirichletH1 O S) :
    restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1))))
      (exteriorGlobalH1Lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone u) =
    compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
      (physicalHilbertLifting D (exteriorInnerTrace D O S u)) := by
  letI := D.geometricAtlas
  change restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (ℝ^(m+1))))
    (compactScalarSobolevMultiplier (⊤ : Opens (ℝ^(m+1))) 2 χ hχ hχc
      (boundaryLiftGlobal D (exteriorInnerTrace D O S u)) +
    zeroExtendWkp0 O.isOpen.measurableSet
      (exteriorInnerLiftDefectH10 D O hΓO S hS hfaces χ hχ hχc hχzero hχone u)) = _
  rw [map_add,restrict_zeroExtend_H10_disjoint D.carrier O hDO,add_zero,
    restrict_compactScalarSobolevMultiplier]
  change compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
    (restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1))))
      (SobolevSpace.Extension.C1.extensionCLM
        (Ω := (D.carrier : Set (ℝ^(m+1))))
        (physicalHilbertLifting D (exteriorInnerTrace D O S u)))) = _
  rw [restrict_C1Extension_eq]

end WeightedCalderon.PhysicalExterior
