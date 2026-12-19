module
public import FullHolderCoordinateNormBounds
public import Mathlib.Topology.Order.Compact
/-! Genuine uniform positivity on a Banach neighborhood of EVERY strictly
positive full C1alpha coefficient on a compact carrier. The floor and
radius are constructed from the actual minimum, before all perturbations.
No positive-radius or lower-bound certificate is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)

theorem fullHolder1_exists_uniform_positive_norm_neighborhood
    (f0 : FullHolder1 X n r U hU a)
    (hPositive : ∀ x,0<holderScalarValue X f0.val.1 x) :
    ∃ e : ℝ,0<e ∧ ∀ f : FullHolder1 X n r U hU a,
      ‖f-f0‖<e → ∀ x,e≤holderScalarValue X f.val.1 x := by
  have hCont : Continuous (fun x => holderScalarValue X f0.val.1 x) :=
    f0.val.1.val.1.continuous
  obtain ⟨x,hx,hMin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set X).Nonempty) hCont.continuousOn
  refine ⟨holderScalarValue X f0.val.1 x/2,half_pos (hPositive x),?_⟩
  intro f hNear y
  have hBound : ‖holderScalarValue X f.val.1 y-holderScalarValue X f0.val.1 y‖<
      holderScalarValue X f0.val.1 x/2 :=
    (fullHolder1_value_norm_le X n r U hU a (f-f0) y).trans_lt hNear
  have hBase : holderScalarValue X f0.val.1 x ≤ holderScalarValue X f0.val.1 y :=
    hMin (Set.mem_univ y)
  have hLower := (abs_lt.mp hBound).1
  linarith

end WeightedCalderon.HolderBanach
end
