module
public import FullHolderDirichletJetPairReadings
/-! The true normalized Banach gradient stays small on every parameter
line through its own background. No spatial or noncriticality certificate.
Codex AI. -/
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

theorem holder_normalized_gradient_parameter_curve_eventually_small
    (f0 : FullHolder2 X n r U hU a) (inv0 : HolderScalar X a)
    (v : fullHolder2ZeroBoundary X n r U hU a B) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ‖holderNormalizedSquaredLength X n a f0.val.2.1 inv0
        (f0+t • v.val).val.2.1‖ < 1 := by
  let P : ℝ → (Fin n → HolderScalar X a) := fun t =>
    fullHolder2GradientCLM X n r U hU a (f0+t • v.val)
  have hP : Continuous P :=
    (fullHolder2GradientCLM X n r U hU a).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hN : Continuous (fun t : ℝ =>
      holderNormalizedSquaredLength X n a f0.val.2.1 inv0 (P t)) :=
    (holderNormalizedSquaredLength_contDiff X n a f0.val.2.1 inv0).continuous.comp hP
  have hP0 : P 0=f0.val.2.1 := by
    dsimp only [P]
    rw [zero_smul,add_zero]
    rfl
  have hSmall0 : ‖holderNormalizedSquaredLength X n a
      f0.val.2.1 inv0 (P 0)‖ < 1 := by
    rw [hP0]
    simp
  exact hN.norm.continuousAt.eventually (isOpen_Iio.mem_nhds hSmall0)

end WeightedCalderon.HolderBanach
end
