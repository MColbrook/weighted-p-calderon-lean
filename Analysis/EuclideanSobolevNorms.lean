module

public import SmoothQuadraticGraphBounds

/-!
# The manuscript's Euclidean L-infinity and Hilbert Sobolev norms

The source-facing infinity norm is the actual Lp seminorm of the vector
of weak-graph base representatives. It equals the norm of the constructed
Euclidean L-infinity class. Its definition does not depend on embedding data.
-/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory
open scoped ENNReal Sobolev

noncomputable section

def wholeVectorInfinityNorm {n l m : ℕ} (U : WholeVectorHs n l m) : ℝ :=
  lpNorm (wholeVectorBase U) ∞ volume

def euclideanQuadraticBudget {n l m : ℕ} (U V : WholeVectorHs n l m) : ℝ :=
  (wholeVectorInfinityNorm U+wholeVectorInfinityNorm V) * ‖U-V‖ +
    (‖U‖+‖V‖) * wholeVectorInfinityNorm (U-V)

variable {n l m : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem wholeVectorInfinityCLM_norm (hm : (n : ℝ) < 2*(m : ℝ))
    (U : WholeVectorHs n l m) :
    ‖wholeVectorInfinityCLM hm U‖ = wholeVectorInfinityNorm U := by
  rw [Lp.norm_def,eLpNorm_congr_ae (wholeVectorInfinityCLM_ae hm U)]
  exact toReal_eLpNorm

theorem wholeQuadraticBudget_eq_euclidean (hm : (n : ℝ) < 2*(m : ℝ))
    (U V : WholeVectorHs n l m) :
    wholeQuadraticBudget hm U V = euclideanQuadraticBudget U V := by
  simp only [wholeQuadraticBudget,wholeVectorInfinityCLM_norm,euclideanQuadraticBudget]


end

end WeightedCalderon.Nonlinear
