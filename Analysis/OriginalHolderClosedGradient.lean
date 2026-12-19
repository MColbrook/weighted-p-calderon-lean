module
public import OriginalHolderNonlinearModel
public import ActualFiniteGradientCoordinateReadings
/-! Literal Euclidean closed-gradient vector of a genuine full C2alpha
state. Any actual scalar with its true derivative reading has exactly
this gradient at EVERY closed point. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped Gradient
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {m : ℕ}
local notation "E" => Space (m+1)

def originalHolderClosedGradient (D : SmoothBoundedDomain (m+1)) (a : ℝ)
    (f : OriginalHolder2 D a) (x : closure (D.carrier : Set E)) : E :=
  WithLp.toLp 2 (fun i => holderScalarValue _ (f.val.2.1 i) x)

@[simp] theorem originalHolderClosedGradient_apply
    (D : SmoothBoundedDomain (m+1)) (a : ℝ) (f : OriginalHolder2 D a)
    (x : closure (D.carrier : Set E)) (i : Fin (m+1)) :
    originalHolderClosedGradient D a f x i=holderScalarValue _ (f.val.2.1 i) x := rfl

theorem originalHolderClosedGradient_eq_actual_of_fderiv
    (D : SmoothBoundedDomain (m+1)) (a : ℝ) (f : OriginalHolder2 D a)
    (F : E → ℝ)
    (hD : ∀ x : closure (D.carrier : Set E),fderiv ℝ F x=
      ∑ i : Fin (m+1),holderScalarValue _ (f.val.2.1 i) x •
        (EuclideanSpace.proj i : E →L[ℝ] ℝ)) :
    ∀ x : closure (D.carrier : Set E),gradient F x=originalHolderClosedGradient D a f x := by
  intro x
  ext i
  exact Nonlinear.actual_gradient_coordinate_of_fderiv_eq_sum F x
    (fun j => holderScalarValue _ (f.val.2.1 j) x) (hD x) i

end WeightedCalderon.HolderBanach
end
