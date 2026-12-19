module
public import OriginalHolderDirichletCurveSpatialReading
public import OriginalHolderClosedGradient
public import FullHolderZeroShiftReadings
/-! Transparent actual original-data parameter-IFT conclusion.
The parameter and unknown are the FULL prescribed-exponent Banach spaces.
The SAME fixed smooth boundary value is retained for every parameter.
All weak equations and uniqueness statements use the original ALL-W01p
definition. This is an output contract, never a caller certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

def OriginalHolderParameterBranch
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g)
    (Gamma : OriginalHolder1 D a → E → ℝ) (m0 : ℝ)
    (S : OriginalHolder1 D a → OriginalHolderZero D a)
    (W : Set (OriginalHolder1 D a)) : Prop :=
  (originalHolderPartialDerivative D a p gamma fBoundary u g B).IsInvertible ∧
  0 < m0 ∧
  (∃ x0 : E,x0∈closure (D.carrier : Set E) ∧ ‖gradient B.psi x0‖=m0 ∧
    ∀ x∈closure (D.carrier : Set E),m0≤‖gradient B.psi x‖) ∧
  (∀ c,ContDiff ℝ 1 (Gamma c) ∧ HasCompactSupport (Gamma c) ∧
    ∀ x : closure (D.carrier : Set E),
      Gamma c x=holderScalarValue _ c.val.1 x) ∧
  IsOpen W ∧ B.coefficient∈W ∧ S B.coefficient=0 ∧ ContDiffOn ℝ 1 S W ∧
  (∃ (O : Set (OriginalHolder1 D a×OriginalHolderZero D a)) (e : ℝ),
    0 < e ∧ IsOpen O ∧ (B.coefficient,0)∈O ∧
    ContDiffOn ℝ 1
      (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1) O ∧
    ∀ c∈W,(c,S c)∈O ∧
      originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1 (c,S c)=0 ∧
      ∀ x : closure (D.carrier : Set E),e≤Gamma c x) ∧
  ∀ c∈W,∃ F : E → ℝ,
    ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
    EqOn F fBoundary (frontier (D.carrier : Set E)) ∧
    (∀ x : closure (D.carrier : Set E),
      F x=holderScalarValue _
        (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
          (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
          {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar (S c)).val.1 x) ∧
    (∀ i : Fin (m+1),∀ x : closure (D.carrier : Set E),
      gradient F x i=holderScalarValue _
        ((holderFull2Shift (closure (D.carrier : Set E)) (m+1)
          (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
          {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar (S c)).val.2.1 i) x) ∧
    (∀ x∈closure (D.carrier : Set E),m0/2≤‖gradient F x‖) ∧
    IsWeakSolution D.carrier p (Gamma c) F (gradient F) ∧
    SameTrace D.carrier p F fBoundary (gradient F) (gradient fBoundary) ∧
    ∀ (v : E → ℝ) (h : E → E),
      IsWeakSolution D.carrier p (Gamma c) v h →
      SameTrace D.carrier p v fBoundary h (gradient fBoundary) →
      v=ᵐ[domainMeasure D.carrier] F ∧ h=ᵐ[domainMeasure D.carrier] gradient F

end WeightedCalderon.HolderBanach
end
