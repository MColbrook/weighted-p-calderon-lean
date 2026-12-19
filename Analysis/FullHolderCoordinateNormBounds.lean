module
public import FullHolderCoordinateJetReadings
public import FullHolderScalarEvaluation
/-! Point evaluations of the genuine full jet norm control coefficient
positivity and actual gradient coordinates. These are the quantitative
open-neighborhood bounds needed for the parameter IFT. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ)

theorem fullHolder1_value_norm_le (f : FullHolder1 X n r U hU a) (x : X) :
    ‖holderScalarValue X f.val.1 x‖≤‖f‖ := by
  apply (holderScalar_value_bound X f.val.1 x).trans
  change ‖f.val.1‖≤ max ‖f.val.1‖ ‖f.val.2‖
  exact le_max_left _ _

theorem fullHolder2_gradient_coordinate_norm_le
    (f : FullHolder2 X n r U hU a) (i : Fin n) (x : X) :
    ‖holderScalarValue X (f.val.2.1 i) x‖≤‖f‖ := by
  apply (holderScalar_value_bound X (f.val.2.1 i) x).trans
  apply (norm_le_pi_norm f.val.2.1 i).trans
  change ‖f.val.2.1‖≤ max ‖f.val.1‖ (max ‖f.val.2.1‖ ‖f.val.2.2‖)
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem fullHolder1_positive_of_norm_sub_lt
    (f0 f : FullHolder1 X n r U hU a) (c : ℝ)
    (hBase : ∀ x,c≤holderScalarValue X f0.val.1 x)
    (hNear : ‖f-f0‖<c) :
    ∀ x,0<holderScalarValue X f.val.1 x := by
  intro x
  have hBound : ‖holderScalarValue X f.val.1 x-
      holderScalarValue X f0.val.1 x‖<c :=
    (fullHolder1_value_norm_le X n r U hU a (f-f0) x).trans_lt hNear
  have hLower := (abs_lt.mp hBound).1
  linarith [hBase x]

end WeightedCalderon.HolderBanach
end
