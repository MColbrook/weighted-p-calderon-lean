module
public import ExteriorH1Gluing

/-! A genuine bounded global H1 field for every exterior state and every
actual H01(D) correction. The exterior restriction is EXACTLY the given
whole outer-zero-trace state. The interior restriction is EXACTLY the
same cutoff physical boundary lift plus the actual interior correction.
This is Sobolev gluing; no physical weak PDE or Green representation is
assumed or concluded. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open WeightedCalderon.WeakProblem
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)]
variable (D : SmoothBoundedDomain (m+1)) (O : Opens (ℝ^(m+1)))
variable [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
variable (hΓO : frontier (D.carrier : Set (ℝ^(m+1))) ⊆ frontier (O : Set (ℝ^(m+1))))
variable (S : Set (ℝ^(m+1))) (hS : MeasurableSet S)
variable (hfaces : frontier (O : Set (ℝ^(m+1))) ⊆
  frontier (D.carrier : Set (ℝ^(m+1))) ∪ S)
variable (χ : ℝ^(m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
variable (hχzero : EqOn χ (fun _ => 0) S)
variable (hχone : EqOn χ (fun _ => 1) (frontier (D.carrier : Set (ℝ^(m+1)))))

def exteriorInteriorGlobalH1Gluing :
    (partialDirichletH1 O S ×
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (ℝ^(m+1)))) →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set (ℝ^(m+1))) :=
  (exteriorGlobalH1Lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone).comp
    (ContinuousLinearMap.fst ℝ _ _) +
  (zeroExtendWkp0 D.carrier.isOpen.measurableSet).comp
    (ContinuousLinearMap.snd ℝ _ _)

theorem exteriorInteriorGlobalH1Gluing_exterior
    (hDO : Disjoint (D.carrier : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))))
    (u : partialDirichletH1 O S)
    (W : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (ℝ^(m+1)))) :
    restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
      (exteriorInteriorGlobalH1Gluing D O hΓO S hS hfaces χ hχ hχc hχzero hχone
        (u,W)) =
    (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) := by
  change restrictCLM O.isOpen.measurableSet (subset_univ (O : Set (ℝ^(m+1))))
    (exteriorGlobalH1Lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone u +
      zeroExtendWkp0 D.carrier.isOpen.measurableSet W) = _
  rw [map_add,exteriorGlobalH1Lift_restrict_exterior,
    restrict_zeroExtend_H10_disjoint O D.carrier hDO.symm,add_zero]

theorem exteriorInteriorGlobalH1Gluing_interior
    (hDO : Disjoint (D.carrier : Set (ℝ^(m+1))) (O : Set (ℝ^(m+1))))
    (u : partialDirichletH1 O S)
    (W : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (ℝ^(m+1)))) :
    restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (ℝ^(m+1))))
      (exteriorInteriorGlobalH1Gluing D O hΓO S hS hfaces χ hχ hχc hχzero hχone
        (u,W)) =
    compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
      (physicalHilbertLifting D (exteriorInnerTrace D O S u)) +
    (W : HkSpaceOn (m+1) 1 (D.carrier : Set (ℝ^(m+1)))) := by
  change restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (ℝ^(m+1))))
    (exteriorGlobalH1Lift D O hΓO S hS hfaces χ hχ hχc hχzero hχone u +
      zeroExtendWkp0 D.carrier.isOpen.measurableSet W) = _
  rw [map_add,exteriorGlobalH1Lift_restrict_interior D O hΓO S hS hfaces χ hχ hχc
    hχzero hχone hDO,restrict_zeroExtend_H10]

end WeightedCalderon.PhysicalExterior
