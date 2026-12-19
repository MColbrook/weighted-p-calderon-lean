module
public import ActualComplexProductPositive
/-! Exact real/imaginary squared norms for the SAME complexified original
operator and Hessian fields. The real zero-imaginary subspace is retained.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.TransverseFourier
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

theorem actualComplexProductPositive_real_pair_norm_sq
    (h : ℝ) (b : Fin n) (I : Finset (Fin n)) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (v w : SmoothTest Ω) :
    ‖actualComplexTestToL2
      (actualComplexProductPositive h b I k hk (actualComplexTestOfRealPair v w))‖^2 =
      ‖toL2 (productPositive h b I k hk v)‖^2+
      ‖toL2 (productPositive h b I k hk w)‖^2 := by
  rw [actualComplexTestToL2_norm_sq,actualComplexProductPositive_re,
    actualComplexProductPositive_im,actualComplexTestOfRealPair_re,
    actualComplexTestOfRealPair_im]

theorem actualComplexScaledSecond_real_pair_norm_sq
    (h : ℝ) (i j : Fin n) (v w : SmoothTest Ω) :
    ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative i
      (actualComplexCoordinateTestDerivative j (actualComplexTestOfRealPair v w)))‖^2 =
      ‖toL2 (h^2 • coordinateTestDerivative i (coordinateTestDerivative j v))‖^2+
      ‖toL2 (h^2 • coordinateTestDerivative i (coordinateTestDerivative j w))‖^2 := by
  rw [actualComplexTestToL2_norm_sq]
  simp only [map_smul,actualComplexCoordinateTestDerivative_projection,
    actualComplexTestOfRealPair_re,actualComplexTestOfRealPair_im]

end WeightedCalderon.TransverseFourier
end
