module
public import ActualSingularInteriorH1
public import SingularRegularLift
public import PhysicalInterfaceIntegralSplit
public import PhysicalSmoothTestGradient
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-! Genuine ambient smooth tests supported in an actual positive interior
regular band are singular-admissible on D, even when their support crosses
the physical frontier. Bounds use the true compact smooth gradient and
actual graph restriction; no test-admissibility or critical-set certificate
is supplied. Codex AI; attributed regular-lift
integrability, physical square-root tensor and Sobolev graph proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open EllipticPdes SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem actual_singular_global_test_admissible
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (δ : ℝ) (hδ : 0<δ) (V : Set (Space (m+1)))
    (hband : ∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖)
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun⊆V) :
    let U := restrictCLM D.carrier.isOpen.measurableSet
      (subset_univ (D.carrier : Set (Space (m+1))))
      (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ)
    SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM U))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) := by
  let b := actualContinuousSourceBounds D p γ a hγ ha
  let Φ := testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ
  let U := restrictCLM D.carrier.isOpen.measurableSet
    (subset_univ (D.carrier : Set (Space (m+1)))) Φ
  let G := physicalLpOfL2 D hp2 (wkpGradientCLM U)
  letI : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m+1)))) := D.domainMeasure_finite
  have hφ1 : ContDiff ℝ 1 φ.1.toFun := φ.1.contDiff.of_le (by simp)
  have hc : Continuous (gradient φ.1.toFun) :=
    (InnerProductSpace.toDual ℝ (Space (m+1))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  obtain ⟨B0,hB0⟩ := φ.1.hasCompactSupport.exists_bound_of_continuousOn hc.continuousOn
  have hB : 0 < |B0|+1 := by positivity
  have hb (x : Space (m+1)) : ‖gradient φ.1.toFun x‖≤|B0|+1 := by
    by_cases hx : x∈tsupport φ.1.toFun
    · exact (hB0 x hx).trans ((le_abs_self B0).trans (by linarith))
    · rw [physicalSmoothTest_gradient_zero_off_support (tsupport φ.1.toFun)
        φ subset_rfl x hx,norm_zero]
      exact hB.le
  have hUgrad := physicalTestRestriction_gradient_ae D.carrier φ
  have hG := (coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM U)).trans hUgrad
  have hbound : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,
      ‖G x‖≤|B0|+1 := by
    filter_upwards [hG] with x hx
    exact (congrArg norm hx).le.trans (hb x)
  have hwindow : ∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,
      G x=0 ∨ δ≤‖a x‖ := by
    filter_upwards [hG,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
    by_cases hxV : x∈V
    · exact Or.inr (hband x ⟨hxD,hxV⟩)
    · exact Or.inl (hx.trans (physicalSmoothTest_gradient_zero_off_support V φ hφ x hxV))
  exact SingularRecovery.zero_admissible_of_regular_lift b.upper δ (|B0|+1)
    hp hp2 b.upper_nonneg hδ hB γ a b.weight_measurable b.field_measurable
      b.weight_nonneg b.weight_upper G hbound hwindow

end WeightedCalderon.PhysicalExterior
