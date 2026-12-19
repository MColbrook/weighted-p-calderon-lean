module

public import SmoothVectorAlgebra

/-! # Pointwise Euclidean bounds from genuine continuous L-infinity data -/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open scoped ENNReal Sobolev ContDiff Distributions

variable {n l : ℕ} [NeZero n]

theorem continuous_norm_le_lpNorm_top
    {E : Type*} [NormedAddCommGroup E]
    (f : ℝ^n → E) (hf : Continuous f) (hm : MemLp f ∞ volume) (x : ℝ^n) :
    ‖f x‖ ≤ lpNorm f ∞ volume := by
  have hb : ∀ᵐ y ∂volume, ‖(‖f y‖ : ℝ)‖ ≤ lpNorm f ∞ volume := by
    simpa only [norm_norm] using ae_le_lpNorm_exponent_top hm
  simpa only [norm_norm] using
    continuous_norm_le_of_ae (fun y => ‖f y‖) hf.norm (lpNorm f ∞ volume) hb x

theorem smoothVectorValue_pointwise_le
    (f : Fin l → CompactScalar n) (x : ℝ^n) :
    ‖smoothVectorValue f x‖ ≤ lpNorm (smoothVectorValue f) ∞ volume :=
  continuous_norm_le_lpNorm_top _ (smoothVectorValue_contDiff f).continuous
    (smoothVectorValue_memLp f ∞) x


end WeightedCalderon.Nonlinear
