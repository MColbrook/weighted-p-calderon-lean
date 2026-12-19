module

public import CappedRelativeFluxScale
public import CappedLevelCoefficient

/-!
# The actual constitutive-scale-normalized capped flux and its derivative

The normalizing factor is a genuine constant in the gradient variable.
Mathlib's true scalar chain rule identifies its actual Frechet derivative
and hence every literal native Jacobian entry. Smoothness is proved from
the actual positive-epsilon capped flux. No derivative identity is an
assumption and no native numerical execution is used.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set PDE.Analysis
open scoped InnerProductSpace ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def cappedScaleNormalizedFlux (p μ ε L : ℝ) (a : E) : E :=
  ((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L a

theorem cappedScaleNormalizedFlux_contDiff (p μ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ContDiff ℝ (⊤ : ℕ∞) (cappedScaleNormalizedFlux p μ ε L : E → E) := by
  exact (cappedRegularizedFlux_contDiff p 1 ε L hε hL).const_smul _

theorem hasFDerivAt_cappedScaleNormalizedFlux (p μ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (a : E) :
    HasFDerivAt (cappedScaleNormalizedFlux p μ ε L)
      (((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedTensor p 1 ε L a) a := by
  exact (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL a).const_smul _

theorem jacobianMatrix_cappedScaleNormalizedFlux {n : ℕ}
    (p μ ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix (cappedScaleNormalizedFlux p μ ε L) a i j =
      ((ε+μ^2)^((p-2)/2))⁻¹ * jacobianMatrix (cappedRegularizedFlux p 1 ε L) a i j := by
  rw [jacobianMatrix_apply_eq_fderiv (hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hL a).differentiableAt,
    (hasFDerivAt_cappedScaleNormalizedFlux p μ ε L hε hL a).fderiv,
    jacobianMatrix_apply_eq_fderiv (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL a).differentiableAt,
    (hasFDerivAt_cappedRegularizedFlux p 1 ε L hε hL a).fderiv]
  rfl


end WeightedCalderon.CriticalRegularity
