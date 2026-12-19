module
public import FullHolderZeroShiftReadings
public import FullHolderCoordinateNormBounds
public import PDE.Analysis.Normed.PiLp.CompareExp
/-! The full C2alpha norm controls the ENTIRE actual gradient change.
A constructed norm neighborhood therefore preserves the literal half
background-gradient floor, uniformly on the whole closed carrier.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

theorem fullHolder_actual_gradient_perturbation_norm_bound
    (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B)
    (G0 G : X → EuclideanSpace ℝ (Fin n))
    (hG0 : ∀ i x,G0 x i=holderScalarValue X (f0.val.2.1 i) x)
    (hG : ∀ i x,G x i=holderScalarValue X
      ((holderFull2Shift X n r U hU a B f0 v).val.2.1 i) x) :
    ∀ x,‖G x-G0 x‖≤(n : ℝ)*‖v‖ := by
  intro x
  calc
    ‖G x-G0 x‖≤∑ i : Fin n,‖(G x-G0 x) i‖ := PiLp.norm_le_sum_norm _
    _=∑ i : Fin n,‖holderScalarValue X (v.val.val.2.1 i) x‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      change G x i-G0 x i=_
      rw [hG i x,hG0 i x,holderFull2Shift_gradient_value]
      ring
    _≤∑ _i : Fin n,‖v‖ := Finset.sum_le_sum (fun i _ =>
      fullHolder2_gradient_coordinate_norm_le X n r U hU a v.val i x)
    _=(n : ℝ)*‖v‖ := by simp

theorem fullHolder_actual_gradient_half_floor
    (f0 : FullHolder2 X n r U hU a)
    (v : fullHolder2ZeroBoundary X n r U hU a B)
    (G0 G : X → EuclideanSpace ℝ (Fin n))
    (hG0 : ∀ i x,G0 x i=holderScalarValue X (f0.val.2.1 i) x)
    (hG : ∀ i x,G x i=holderScalarValue X
      ((holderFull2Shift X n r U hU a B f0 v).val.2.1 i) x)
    (m0 : ℝ) (hm0 : 0 < m0) (hFloor : ∀ x,m0≤‖G0 x‖)
    (hNear : ‖v‖ < m0/(2*((n : ℝ)+1))) :
    ∀ x,m0/2≤‖G x‖ := by
  intro x
  have hPerturb := fullHolder_actual_gradient_perturbation_norm_bound
    X n r U hU a B f0 v G0 G hG0 hG x
  have hMul := (lt_div_iff₀ (show 0<2*((n : ℝ)+1) by positivity)).mp hNear
  have hDiff := norm_sub_norm_le (G0 x) (G x)
  rw [norm_sub_rev] at hDiff
  have hBase := hFloor x
  nlinarith [norm_nonneg v]

end WeightedCalderon.HolderBanach
end
