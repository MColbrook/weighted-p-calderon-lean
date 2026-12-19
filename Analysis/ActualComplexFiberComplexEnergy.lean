module
public import ActualComplexFiberSelfInnerImaginary
/-! Literal complex L2 energy, with the actual integral of k*|v|^2.
No coercion to a different real inner product or supplied energy identity is
used. Codex AI; actual compact-test IBP and Mathlib integration reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set Filter WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : TopologicalSpace.Opens (Space 1)}

theorem actualComplexTestMultiplier_real_energy
    (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    inner ℝ (actualComplexTestToL2 (actualComplexTestMultiplier k hk v))
      (actualComplexTestToL2 v)=∫ x, k x*‖v x‖^2 := by
  let vr := TestFunction.postcompCLM Complex.reCLM v
  let vi := TestFunction.postcompCLM Complex.imCLM v
  rw [actualComplexTestToL2_real_inner]
  simp only [actualComplexTestMultiplier_projection]
  have hSum := integral_add
    (pairing_integrable (multiplier k hk vr) vr)
    (pairing_integrable (multiplier k hk vi) vi)
  change (∫ x,((k x*(v x).re)*(v x).re)+((k x*(v x).im)*(v x).im))=
    (∫ x,(k x*(v x).re)*(v x).re)+(∫ x,(k x*(v x).im)*(v x).im) at hSum
  change (∫ x,(k x*(v x).re)*(v x).re)+
    (∫ x,(k x*(v x).im)*(v x).im)=_
  rw [←hSum]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change k x*(v x).re*(v x).re+k x*(v x).im*(v x).im=k x*‖v x‖^2
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring)

theorem actualComplexOneDimensionalFourierFiber_complex_energy
    (h mu : ℝ) (k : Space 1→ℝ) (hk : ContDiff ℝ ∞ k)
    (v : TestFunction Ω ℂ (⊤ : ℕ∞)) :
    inner ℂ (actualComplexTestToL2
      (actualComplexOneDimensionalFourierFiber h mu k hk v))
      (actualComplexTestToL2 v)=
      ((h^2*‖actualComplexTestToL2 (actualComplexCoordinateTestDerivative 0 v)‖^2+
        mu*(∫ x, k x*‖v x‖^2) : ℝ) : ℂ) := by
  apply Complex.ext
  · change (inner ℂ (actualComplexTestToL2
        (actualComplexOneDimensionalFourierFiber h mu k hk v))
        (actualComplexTestToL2 v)).re=
      h^2*‖actualComplexTestToL2 (actualComplexCoordinateTestDerivative 0 v)‖^2+
        mu*(∫ x, k x*‖v x‖^2)
    rw [←actualComplexL2_real_inner_eq_re,
      actualComplexOneDimensionalFourierFiber_real_energy,
      actualComplexTestMultiplier_real_energy]
  · simpa only [Complex.ofReal_im] using
      actualComplexOneDimensionalFourierFiber_self_inner_im h mu k hk v

end WeightedCalderon.CompactTest
end
