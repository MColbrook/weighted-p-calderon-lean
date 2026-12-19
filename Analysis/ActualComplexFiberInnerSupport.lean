module
public import ActualComplexOneDimensionalFourierFiberEstimates
/-! Literal complex-fiber inner-product support. The actual real and complex
L2 pairings are compared by their common norm polarization, avoiding an
unproved scalar-restriction identification. Exact scalar compatibility,
real formal symmetry and full real energy use genuine compact tests.
Codex AI; Mathlib polarization and attributed compact-test IBP. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set Filter WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actualComplexL2_real_inner_eq_re {n : ℕ}
    (u v : Lp ℂ 2 (volume : Measure (Space n))) :
    inner ℝ u v=(inner ℂ u v).re := by
  have hr := norm_add_sq_real u v
  have hc := norm_add_sq (𝕜:=ℂ) u v
  change ‖u+v‖^2=‖u‖^2+2*(inner ℂ u v).re+‖v‖^2 at hc
  nlinarith only [hr,hc]

theorem actualComplexTestToL2_smul {n : ℕ}
    {Ω : TopologicalSpace.Opens (Space n)}
    (c : ℂ) (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    actualComplexTestToL2 (c • v)=c • actualComplexTestToL2 v := by
  apply Lp.ext
  filter_upwards [actualComplexTestToL2_coe_ae (c • v),
    actualComplexTestToL2_coe_ae v,
    Lp.coeFn_smul c (actualComplexTestToL2 v)] with x hc hv hL
  rw [hc,hL]
  change c • v x = c • ((actualComplexTestToL2 v) x)
  rw [hv]

variable {Ω : TopologicalSpace.Opens (Space 1)}

theorem actualOneDimensionalFourierFiber_symmetric
    (h mu : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v w : SmoothTest Ω) :
    pairing (actualOneDimensionalFourierFiber h mu k hk v) w=
      pairing v (actualOneDimensionalFourierFiber h mu k hk w) := by
  have hSecond :
      pairing (coordinateTestDerivative 0 (coordinateTestDerivative 0 v)) w=
        pairing v (coordinateTestDerivative 0 (coordinateTestDerivative 0 w)) := by
    simpa only [coordinateTestDerivative_apply] using
      pairing_derivative_twice (EuclideanSpace.basisFun (Fin 1) ℝ 0) v w
  have hMult : pairing (multiplier k hk v) w=pairing v (multiplier k hk w) := by
    unfold pairing
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      change (k x*v x)*w x=v x*(k x*w x)
      ring)
  simp only [actualOneDimensionalFourierFiber,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,pairing_add_left,pairing_add_right,
    pairing_smul_left,pairing_smul_right]
  rw [hSecond,hMult]

theorem actualComplexOneDimensionalFourierFiber_real_energy
    (h mu : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    inner ℝ (actualComplexTestToL2
      (actualComplexOneDimensionalFourierFiber h mu k hk v))
      (actualComplexTestToL2 v)=
      h^2*‖actualComplexTestToL2 (actualComplexCoordinateTestDerivative 0 v)‖^2+
        mu*inner ℝ (actualComplexTestToL2 (actualComplexTestMultiplier k hk v))
          (actualComplexTestToL2 v) := by
  rw [actualComplexTestToL2_real_inner]
  simp only [actualComplexOneDimensionalFourierFiber_re,
    actualComplexOneDimensionalFourierFiber_im]
  rw [actualOneDimensionalFourierFiber_energy,
    actualOneDimensionalFourierFiber_energy,
    actualComplexTestToL2_norm_sq,actualComplexTestToL2_real_inner]
  simp only [actualComplexCoordinateTestDerivative_projection,
    actualComplexTestMultiplier_projection,toL2_norm_sq]
  ring

end WeightedCalderon.CompactTest
end
