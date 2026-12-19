module

public import HilbertZeroWeightedClosure
public import PhysicalBoundaryForm
public import PhysicalTraceKernel
public import FractionalTraceOperator

/-!
# Physical superquadratic boundary operator and actual trace localization

Actual H1-zero-trace approximation proves that two genuine H1 extensions
with the same physical trace give the same weighted affine minimizer.
The resulting bounded symmetric H^(1/2) to H^(-1/2) operator is independent
of the actual interior extension. Localizing the interior lift by χ is
proved to be exactly the same physical boundary multiplier on both slots.
The fixed-background gradient bound remains explicitly displayed.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable (D : SmoothBoundedDomain (m + 1)) (hp : 2 < p) (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
  (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
  (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
  (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
  (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
  (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
  (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)

def superquadraticPhysicalTensorLift :
    BoundaryData D 2 →L[ℝ] Lp (Space (m + 1)) 2 (domainMeasure D.carrier) :=
  (superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound).comp
    ((wkpGradientCLM (n := m + 1) (p := (2 : ENNReal))).comp (physicalHilbertLifting D))

def superquadraticPhysicalBoundaryForm : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
  HilbertBoundary.projectedBoundaryForm
    (WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha)
    (superquadraticPhysicalTensorLift D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound)

theorem superquadraticPhysicalBoundaryForm_symmetric (F H : BoundaryData D 2) :
    superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound F H =
      superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound H F :=
  HilbertBoundary.boundaryForm_symmetric _ F H

theorem superquadratic_residualGradient_eq_of_trace_eq
    (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (htrace : physicalTraceTwo D U = physicalTraceTwo D V) :
    HilbertAffine.residualProjection
        (WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha)
        (superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound (wkpGradientCLM U)) =
      HilbertAffine.residualProjection
        (WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha)
        (superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound (wkpGradientCLM V)) := by
  have hz := (physicalTraceTwo_eq_iff_sub_mem_H10 D U V).mp htrace
  let W : H¹₀((D.carrier : Set (Space (m + 1)))) := ⟨U - V, hz⟩
  apply HilbertAffine.residualProjection_eq_of_sub_mem
  have hmem := superquadratic_H10_weightedGradient_mem_closure D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound W
  simpa only [W, map_sub] using hmem

theorem superquadraticPhysicalBoundaryForm_extension
    (F H : BoundaryData D 2) (U V : H¹((D.carrier : Set (Space (m + 1)))))
    (hU : physicalTraceTwo D U = physicalBoundaryValueTwo D F)
    (hV : physicalTraceTwo D V = physicalBoundaryValueTwo D H) :
    superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound F H =
      ⟪HilbertAffine.residualProjection
        (WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha)
        (superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound (wkpGradientCLM U)),
        superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound (wkpGradientCLM V)⟫_ℝ := by
  let M := WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha
  let T2 := superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound
  have hFU := superquadratic_residualGradient_eq_of_trace_eq D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound
    (physicalHilbertLifting D F) U ((physicalTraceTwo_lifting D F).trans hU.symm)
  have hHV := superquadratic_residualGradient_eq_of_trace_eq D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound
    (physicalHilbertLifting D H) V ((physicalTraceTwo_lifting D H).trans hV.symm)
  change ⟪HilbertAffine.residualProjection M (T2 (wkpGradientCLM (physicalHilbertLifting D F))),
    HilbertAffine.residualProjection M (T2 (wkpGradientCLM (physicalHilbertLifting D H)))⟫_ℝ = _
  rw [hFU, hHV]
  exact HilbertBoundary.projectedBoundaryForm_conormal M (ContinuousLinearMap.id ℝ _)
    (T2 (wkpGradientCLM U)) (T2 (wkpGradientCLM V))

theorem superquadraticPhysicalLocalizedForm_same_boundary_cutoff
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F H : BoundaryData D 2) :
    superquadraticPhysicalLocalizedForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound χ hχ hχc F H =
      superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound
        (physicalBoundaryCutoff D χ hχ hχc F) (physicalBoundaryCutoff D χ hχ hχc H) := by
  have hF := superquadraticPhysicalBoundaryForm_extension D hp C N hC hN γ a hγm hγnonneg hγhi ha haBound
    (physicalBoundaryCutoff D χ hχ hχc F) (physicalBoundaryCutoff D χ hχ hχc H)
    (physicalCutoffHilbertLifting D χ hχ hχc F) (physicalCutoffHilbertLifting D χ hχ hχc H)
    (by rw [physicalBoundaryCutoff_value, physicalCutoffHilbertLifting_trace])
    (by rw [physicalBoundaryCutoff_value, physicalCutoffHilbertLifting_trace])
  rw [hF]
  exact HilbertBoundary.projectedBoundaryForm_conormal
    (WeightedCompletion.weightedGradientClosure C hp hC γ a hγm hγnonneg hγhi ha)
    ((superquadraticTensorSqrtLpTwo p C N hp.le hC hN γ a hγm ha.aestronglyMeasurable hγnonneg hγhi haBound).comp
      (physicalCutoffGradientLifting D χ hχ hχc)) F H

end WeightedCalderon.WeakProblem

end
