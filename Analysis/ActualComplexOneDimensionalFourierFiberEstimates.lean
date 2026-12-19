module
public import ActualComplexOneDimensionalFourierFiber
/-! The exact D119-D121 estimates on the FULL complex compact-test carrier.
All norms are genuine complex Lebesgue L2 norms. The actual real L2 pairing
of the complex fiber supplies positivity/Cauchy-Schwarz; Pythagoras transfers
the two real estimates with the SAME constants. ALL mu>=0 includes ZERO.
No derivative of k, norm equivalence assumption or fiber certificate.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : TopologicalSpace.Opens (Space 1)}

theorem actualComplexOneDimensionalFourierFiber_estimates
    (h μ : ℝ) (hμ : 0≤μ)
    (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ x,κ≤k x) (hupper : ∀ x,|k x|≤C)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    (μ*κ*‖actualComplexTestToL2 v‖^2 ≤
        inner ℝ (actualComplexTestToL2
          (actualComplexOneDimensionalFourierFiber h μ k hk v))
          (actualComplexTestToL2 v) ∧
      inner ℝ (actualComplexTestToL2
          (actualComplexOneDimensionalFourierFiber h μ k hk v))
          (actualComplexTestToL2 v) ≤
        ‖actualComplexTestToL2 (actualComplexOneDimensionalFourierFiber h μ k hk v)‖*
          ‖actualComplexTestToL2 v‖) ∧
    μ*‖actualComplexTestToL2 v‖ ≤
      κ⁻¹*‖actualComplexTestToL2
        (actualComplexOneDimensionalFourierFiber h μ k hk v)‖ ∧
    ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative 0
      (actualComplexCoordinateTestDerivative 0 v))‖ ≤
      (1+C/κ)*‖actualComplexTestToL2
        (actualComplexOneDimensionalFourierFiber h μ k hk v)‖ ∧
    μ*‖actualComplexTestToL2 (h • actualComplexCoordinateTestDerivative 0 v)‖^2 ≤
      κ⁻¹*‖actualComplexTestToL2
        (actualComplexOneDimensionalFourierFiber h μ k hk v)‖^2 := by
  let vr : SmoothTest Ω := TestFunction.postcompCLM Complex.reCLM v
  let vi : SmoothTest Ω := TestFunction.postcompCLM Complex.imCLM v
  let Lr : SmoothTest Ω→ₗ[ℝ]SmoothTest Ω := actualOneDimensionalFourierFiber h μ k hk
  let Lv := actualComplexOneDimensionalFourierFiber h μ k hk v
  have hRe := actualOneDimensionalFourierFiber_estimates
    h μ hμ k hk κ C hκ hC hlower hupper vr
  have hIm := actualOneDimensionalFourierFiber_estimates
    h μ hμ k hk κ C hκ hC hlower hupper vi
  have hInv : 0≤κ⁻¹ := inv_nonneg.mpr hκ.le
  have hBeta : 0≤1+C/κ := add_nonneg (by norm_num) (div_nonneg hC hκ.le)
  have hNv : ‖actualComplexTestToL2 v‖^2=‖toL2 vr‖^2+‖toL2 vi‖^2 :=
    actualComplexTestToL2_norm_sq v
  have hNL : ‖actualComplexTestToL2 Lv‖^2=
      ‖toL2 (Lr vr)‖^2+‖toL2 (Lr vi)‖^2 :=
    actualComplexTestOfRealPair_norm_sq _ _
  have hNS : ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative 0
        (actualComplexCoordinateTestDerivative 0 v))‖^2=
      ‖toL2 (h^2 • coordinateTestDerivative 0 (coordinateTestDerivative 0 vr))‖^2+
      ‖toL2 (h^2 • coordinateTestDerivative 0 (coordinateTestDerivative 0 vi))‖^2 := by
    rw [actualComplexTestToL2_norm_sq]
    simp only [map_smul,actualComplexCoordinateTestDerivative_projection,vr,vi]
  have hNF : ‖actualComplexTestToL2
        (h • actualComplexCoordinateTestDerivative 0 v)‖^2=
      ‖toL2 (h • coordinateTestDerivative 0 vr)‖^2+
      ‖toL2 (h • coordinateTestDerivative 0 vi)‖^2 := by
    rw [actualComplexTestToL2_norm_sq]
    simp only [map_smul,actualComplexCoordinateTestDerivative_projection,vr,vi]
  have hLower : μ*κ*‖actualComplexTestToL2 v‖^2 ≤
      inner ℝ (actualComplexTestToL2 Lv) (actualComplexTestToL2 v) := by
    change μ*κ*‖actualComplexTestToL2 v‖^2 ≤
      inner ℝ (actualComplexTestToL2
        (actualComplexOneDimensionalFourierFiber h μ k hk v))
        (actualComplexTestToL2 v)
    rw [actualComplexTestToL2_real_inner,
      actualComplexOneDimensionalFourierFiber_re,
      actualComplexOneDimensionalFourierFiber_im,hNv,mul_add]
    exact add_le_add hRe.1.1 hIm.1.1
  have hValue : μ*‖actualComplexTestToL2 v‖≤κ⁻¹*‖actualComplexTestToL2 Lv‖ := by
    apply (sq_le_sq₀ (mul_nonneg hμ (norm_nonneg _))
      (mul_nonneg hInv (norm_nonneg _))).mp
    have hSqRe := (sq_le_sq₀ (mul_nonneg hμ (norm_nonneg _))
      (mul_nonneg hInv (norm_nonneg _))).mpr hRe.2.1
    have hSqIm := (sq_le_sq₀ (mul_nonneg hμ (norm_nonneg _))
      (mul_nonneg hInv (norm_nonneg _))).mpr hIm.2.1
    rw [mul_pow,mul_pow,hNv,hNL,mul_add,mul_add]
    simpa only [mul_pow] using add_le_add hSqRe hSqIm
  have hSecond : ‖actualComplexTestToL2 (h^2 • actualComplexCoordinateTestDerivative 0
      (actualComplexCoordinateTestDerivative 0 v))‖≤
      (1+C/κ)*‖actualComplexTestToL2 Lv‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBeta (norm_nonneg _))).mp
    have hSqRe := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hBeta (norm_nonneg _))).mpr hRe.2.2.1
    have hSqIm := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hBeta (norm_nonneg _))).mpr hIm.2.2.1
    rw [mul_pow,hNS,hNL,mul_add]
    simpa only [mul_pow] using add_le_add hSqRe hSqIm
  refine ⟨⟨hLower,real_inner_le_norm _ _⟩,hValue,hSecond,?_⟩
  rw [hNF,hNL,mul_add,mul_add]
  exact add_le_add hRe.2.2.2 hIm.2.2.2

end WeightedCalderon.CompactTest
end
