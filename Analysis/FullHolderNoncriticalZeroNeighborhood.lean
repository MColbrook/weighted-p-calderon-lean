module
public import FullHolderNonlinearDirichletMap
public import FullHolderNoncriticalNeighborhood
/-! An actual open zero-frontier C2alpha neighborhood preserves the
noncritical gradient without a pointwise certificate for perturbations.
The neighborhood is derived by continuity of the normalized squared
length in the full Banach norm. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Type*) [MetricSpace X] [Nonempty X]
variable (n : ℕ) (r : EuclideanSpace ℝ (Fin n) → X)
variable (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (a : ℝ) (B : Set X)

theorem holder_normalized_gradient_zero_neighborhood
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a) :
    ∀ᶠ v : fullHolder2ZeroBoundary X n r U hU a B in 𝓝 0,
      ‖holderNormalizedSquaredLength X n a f0.val.2.1 inv0
        (f0+v.val).val.2.1‖ < 1 := by
  let P : fullHolder2ZeroBoundary X n r U hU a B → (Fin n → HolderScalar X a) :=
    fun v => fullHolder2GradientCLM X n r U hU a (f0+v.val)
  have hP : Continuous P :=
    (fullHolder2GradientCLM X n r U hU a).continuous.comp
      (continuous_const.add
        (fullHolder2ZeroBoundary X n r U hU a B).toSubmodule.subtypeL.continuous)
  have hN : Continuous (fun v : fullHolder2ZeroBoundary X n r U hU a B =>
      holderNormalizedSquaredLength X n a f0.val.2.1 inv0 (P v)) :=
    (holderNormalizedSquaredLength_contDiff X n a f0.val.2.1 inv0).continuous.comp hP
  have hP0 : P 0=f0.val.2.1 := by
    dsimp only [P]
    change (fullHolder2GradientCLM X n r U hU a)
      (f0+(0 : FullHolder2 X n r U hU a))=f0.val.2.1
    rw [add_zero]
    rfl
  have hSmall0 : ‖holderNormalizedSquaredLength X n a
      f0.val.2.1 inv0 (P 0)‖ < 1 := by
    rw [hP0]
    simp
  exact hN.norm.continuousAt.eventually (isOpen_Iio.mem_nhds hSmall0)

theorem holder_gradient_noncritical_zero_neighborhood
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a)
    (hPos : ∀ x,0<∑ i : Fin n,(holderScalarValue X (f0.val.2.1 i) x)^2)
    (hInv : ∀ x,holderScalarValue X inv0 x=
      (∑ i : Fin n,(holderScalarValue X (f0.val.2.1 i) x)^2)⁻¹) :
    ∀ᶠ v : fullHolder2ZeroBoundary X n r U hU a B in 𝓝 0,
      ∀ x,0<∑ i : Fin n,(holderScalarValue X ((f0+v.val).val.2.1 i) x)^2 := by
  filter_upwards [holder_normalized_gradient_zero_neighborhood X n r U hU a B f0 inv0]
    with v hv
  exact fun x => holderSquaredLength_pos_of_normalized_small
    X n a f0.val.2.1 inv0 (f0+v.val).val.2.1 hv x (hPos x) (hInv x)

end WeightedCalderon.HolderBanach
end
