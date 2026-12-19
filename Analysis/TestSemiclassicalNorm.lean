module

public import ModelCoercivity

/-!
# Literal compact-test semiclassical H2 norm

This is the sum of the actual L2 norms of every ordered coordinate
partial derivative through order two, with factors 1,h,h^2.
It is an equivalent standard integer Sobolev norm; no incompatible
norm instance is placed on the test-function LF topology.
-/

@[expose] public section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions InnerProductSpace

noncomputable section

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

def testH2Norm (h : ℝ) (φ : SmoothTest Ω) : ℝ :=
  ‖toL2 φ‖ +
    (∑ i : Fin n, ‖toL2 (h • coordinateTestDerivative i φ)‖) +
    ∑ i : Fin n, ∑ j : Fin n,
      ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖

theorem testH2Norm_nonneg (h : ℝ) (φ : SmoothTest Ω) : 0 ≤ testH2Norm h φ := by
  unfold testH2Norm
  positivity

theorem toL2_norm_le_testH2Norm (h : ℝ) (φ : SmoothTest Ω) :
    ‖toL2 φ‖ ≤ testH2Norm h φ := by
  unfold testH2Norm
  have hfirst : 0 ≤ ∑ i : Fin n, ‖toL2 (h • coordinateTestDerivative i φ)‖ :=
    Finset.sum_nonneg (fun i hi => norm_nonneg _)
  have hsecond : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => norm_nonneg _
  linarith

theorem first_norm_le_testH2Norm (h : ℝ) (i : Fin n) (φ : SmoothTest Ω) :
    ‖toL2 (h • coordinateTestDerivative i φ)‖ ≤ testH2Norm h φ := by
  have hi : ‖toL2 (h • coordinateTestDerivative i φ)‖ ≤
      ∑ j : Fin n, ‖toL2 (h • coordinateTestDerivative j φ)‖ :=
    Finset.single_le_sum (f := fun j => ‖toL2 (h • coordinateTestDerivative j φ)‖)
      (fun j hj => norm_nonneg _) (Finset.mem_univ _)
  have hsecond : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => norm_nonneg _
  unfold testH2Norm
  linarith [norm_nonneg (toL2 φ)]

theorem second_norm_le_testH2Norm (h : ℝ) (i j : Fin n) (φ : SmoothTest Ω) :
    ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ ≤
      testH2Norm h φ := by
  have hj : ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative j φ))‖ ≤
      ∑ b : Fin n,
        ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative b φ))‖ :=
    Finset.single_le_sum
      (f := fun b => ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative b φ))‖)
      (fun b hb => norm_nonneg _) (Finset.mem_univ _)
  have hi : (∑ b : Fin n,
        ‖toL2 (h ^ 2 • coordinateTestDerivative i (coordinateTestDerivative b φ))‖) ≤
      ∑ a : Fin n, ∑ b : Fin n,
        ‖toL2 (h ^ 2 • coordinateTestDerivative a (coordinateTestDerivative b φ))‖ :=
    Finset.single_le_sum
      (f := fun a => ∑ b : Fin n,
        ‖toL2 (h ^ 2 • coordinateTestDerivative a (coordinateTestDerivative b φ))‖)
      (fun a ha => Finset.sum_nonneg fun b hb => norm_nonneg _) (Finset.mem_univ _)
  have hfirst : 0 ≤ ∑ i : Fin n, ‖toL2 (h • coordinateTestDerivative i φ)‖ :=
    Finset.sum_nonneg fun i hi => norm_nonneg _
  unfold testH2Norm
  linarith [hj.trans hi, norm_nonneg (toL2 φ)]

end

end WeightedCalderon.CompactTest
