module
public import FullHolderCoordinateJetReadings
/-! The literal divergence-form matrix operator is an ACTUAL bounded
linear map on the full C2 Holder graph and on its closed zero-boundary
subspace. Multiplication uses the true Banach Holder algebra; the
second row is H_{j i}, matching partial_i(partial_j v).
No operator boundedness or Schauder estimate is assumed. Pinned
Mathlib continuous bilinear multiplication and reviewed full Holder
coordinate graphs are reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (X : Type u) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)

def holderMatrixDivergenceCLM
    (A dA : Fin n → Fin n → HolderScalar X a) :
    FullHolder2 X n r U hU a →L[ℝ] HolderScalar X a :=
  ∑ i : Fin n,∑ j : Fin n,
    ((((ContinuousLinearMap.mul ℝ (HolderScalar X a)) (dA i j)).comp
      ((ContinuousLinearMap.proj j).comp (fullHolder2GradientCLM X n r U hU a))) +
    (((ContinuousLinearMap.mul ℝ (HolderScalar X a)) (A i j)).comp
      (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.proj j)).comp
        (fullHolder2HessianCLM X n r U hU a))))

theorem holderMatrixDivergenceCLM_value
    (A dA : Fin n → Fin n → HolderScalar X a)
    (f : FullHolder2 X n r U hU a) (x : X) :
    holderScalarValue X (holderMatrixDivergenceCLM X n r U hU a A dA f) x =
      ∑ i : Fin n,∑ j : Fin n,
        (holderScalarValue X (dA i j) x*holderScalarValue X (f.val.2.1 j) x+
          holderScalarValue X (A i j) x*holderScalarValue X (f.val.2.2 j i) x) := by
  simp only [holderMatrixDivergenceCLM,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply]
  change (holderScalarEvalAlgHom X a x)
    (∑ i : Fin n,∑ j : Fin n,(dA i j*f.val.2.1 j+A i j*f.val.2.2 j i))=_
  simp only [map_sum,map_add,map_mul] <;> rfl

def holderZeroMatrixDivergenceCLM (B : Set X)
    (A dA : Fin n → Fin n → HolderScalar X a) :
    fullHolder2ZeroBoundary X n r U hU a B →L[ℝ] HolderScalar X a :=
  (holderMatrixDivergenceCLM X n r U hU a A dA).comp
    (fullHolder2ZeroBoundary X n r U hU a B).toSubmodule.subtypeL

theorem holderZeroMatrixDivergenceCLM_value (B : Set X)
    (A dA : Fin n → Fin n → HolderScalar X a)
    (f : fullHolder2ZeroBoundary X n r U hU a B) (x : X) :
    holderScalarValue X (holderZeroMatrixDivergenceCLM X n r U hU a B A dA f) x =
      ∑ i : Fin n,∑ j : Fin n,
        (holderScalarValue X (dA i j) x*holderScalarValue X (f.val.val.2.1 j) x+
          holderScalarValue X (A i j) x*holderScalarValue X (f.val.val.2.2 j i) x) := by
  exact holderMatrixDivergenceCLM_value X n r U hU a A dA f.val x

end WeightedCalderon.HolderBanach
end
