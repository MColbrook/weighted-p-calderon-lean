module
public import PhysicalLayerCoordinates
public import Proof.CalderonN.MetricPullback
public import Proof.CalderonPatch.ChartChange

/-! The actual first-normal layer metric of the constructed physical
normal coordinates. The finite map's basis action is proved; its genuine
pullback preserves smooth SPD structure. The generic block transport
explicitly takes the proved LAST normal block and gives the FIRST block;
the source normal-chart constructor supplies that input. No derivative
or coordinate certificate is inserted. New Codex AI
assembly retaining the attributed Mathlib finite derivative and
OpenAICalderon metric-pair proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem physicalNormalFirstToLast_tangent (m : ℕ) (z : Space (m+1)) (j : Fin m) :
    physicalNormalFirstToLast m z j.castSucc=z j.succ := by
  change physicalLastLayerCoordinates m
    ((CalderonPatch.BoundaryLayer.signedLayerCoordinates (n := m)).symm z) j.castSucc=z j.succ
  rw [physicalLastLayerCoordinates_tangent]
  rfl

theorem physicalNormalFirstToLast_axis_normal (m : ℕ) :
    physicalNormalFirstToLast m (CalderonN.axis (0 : Fin (m+1)))=
      CalderonN.axis (Fin.last m) := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [physicalNormalFirstToLast_height,CalderonN.axis]
  · simp [physicalNormalFirstToLast_tangent,CalderonN.axis]

theorem physicalNormalFirstToLast_axis_tangent (m : ℕ) (j : Fin m) :
    physicalNormalFirstToLast m (CalderonN.axis j.succ)=CalderonN.axis j.castSucc := by
  ext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [physicalNormalFirstToLast_height,CalderonN.axis]
  · simp [physicalNormalFirstToLast_tangent,CalderonN.axis]

variable {m : ℕ}
local instance physicalLayerMetricDim : NeZero (m+1) := ⟨by omega⟩

theorem physicalNormalFirstToLast_pullback_eq_linear (g : CalderonN.MetricField (m+1)) :
    CalderonN.pullbackMetric g (physicalNormalFirstToLast m)=
      CalderonN.linearPullbackMetric g (physicalNormalFirstToLast m) := by
  funext x
  have hD : fderiv ℝ (physicalNormalFirstToLast m) x=
      (physicalNormalFirstToLast m).toContinuousLinearMap :=
    (physicalNormalFirstToLast m).hasFDerivAt.fderiv
  simp only [CalderonN.pullbackMetric,CalderonN.coordinateJacobian,hD,
    CalderonN.linearPullbackMetric]

theorem smoothMetric_physicalNormalFirstToLast
    {U : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)}
    (hg : CalderonN.SmoothMetric U g) :
    CalderonN.SmoothMetric ((physicalNormalFirstToLast m) ⁻¹' U)
      (CalderonN.pullbackMetric g (physicalNormalFirstToLast m)) := by
  rw [physicalNormalFirstToLast_pullback_eq_linear]
  exact CalderonN.smoothMetric_linearPullback hg (physicalNormalFirstToLast m)

theorem normalMetricBlock_first_of_physical_last
    {U : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)}
    (hN : CalderonPatch.HasNormalMetricBlock (Fin.last m) g U) :
    CalderonPatch.HasNormalMetricBlock (0 : Fin (m+1))
      (CalderonN.pullbackMetric g (physicalNormalFirstToLast m))
      ((physicalNormalFirstToLast m) ⁻¹' U) := by
  intro x hx j
  have hD : fderiv ℝ (physicalNormalFirstToLast m) x=
      (physicalNormalFirstToLast m).toContinuousLinearMap :=
    (physicalNormalFirstToLast m).hasFDerivAt.fderiv
  rw [CalderonPatch.pullbackMetric_apply,hD]
  change CalderonN.metricPair g (physicalNormalFirstToLast m x)
    (physicalNormalFirstToLast m (CalderonN.axis 0))
    (physicalNormalFirstToLast m (CalderonN.axis j))=(if (0 : Fin (m+1))=j then 1 else 0)
  rw [physicalNormalFirstToLast_axis_normal]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [physicalNormalFirstToLast_axis_normal]
    simpa [CalderonN.metricPair,CalderonN.axis] using
      hN (physicalNormalFirstToLast m x) hx (Fin.last m)
  · rw [physicalNormalFirstToLast_axis_tangent]
    have hLast : (Fin.last m : Fin (m+1)) ≠ k.castSucc := by
      intro hh
      have hn := congrArg Fin.val hh
      exact (Nat.ne_of_lt k.isLt) hn.symm
    have hZero : (0 : Fin (m+1)) ≠ k.succ := by
      intro hh
      have hn := congrArg Fin.val hh
      change 0=k.val+1 at hn
      omega
    simpa [CalderonN.metricPair,CalderonN.axis,hLast,hZero] using
      hN (physicalNormalFirstToLast m x) hx k.castSucc

end WeightedCalderon.GreenSource
