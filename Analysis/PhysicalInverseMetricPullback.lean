module
public import PhysicalLocalDiffeomorphismEnergy
public import CompactKernelLocalMetricPullback
import Mathlib.Tactic
/-! The literal inverse pullback through a genuine physical local
diffeomorphism recovers the original metric. Inverse derivative
identities follow from actual local inverse germs; no matrix or
metric-inverse certificate is supplied.
Codex AI; attributed coordinate calculus,
actual inverse-germ chain rule and Mathlib matrix algebra reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Matrix Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem actual_local_inverse_coordinateJacobian_mul
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ 1 E E.source)
    (hEi : ContDiffOn ℝ 1 E.symm E.target)
    (x : X n) (hx : x∈E.source) :
    coordinateJacobian E.symm (E x)*coordinateJacobian E x=1 := by
  have hD := ((hEi.contDiffAt (E.open_target.mem_nhds (E.map_source hx))).differentiableAt
    (by norm_num)).hasFDerivAt.comp x
      ((hE.contDiffAt (E.open_source.mem_nhds hx)).differentiableAt
        (by norm_num)).hasFDerivAt
  have hGerm : (E.symm ∘ E)=ᶠ[𝓝 x]id := by
    filter_upwards [E.open_source.mem_nhds hx] with y hy
    exact E.left_inv hy
  have hId := (hD.congr_of_eventuallyEq hGerm.symm).unique (hasFDerivAt_id x)
  have hM := congrArg coordinateMatrix hId
  rw [coordinateMatrix_comp,coordinateMatrix_id] at hM
  exact hM

theorem actual_local_physical_inverse_metric_pullback
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ 1 E E.source)
    (hEi : ContDiffOn ℝ 1 E.symm E.target) (g : MetricField n) :
    EqOn (pullbackMetric (pullbackMetric g E.symm) E) g E.source := by
  intro x hx
  have hJ := actual_local_inverse_coordinateJacobian_mul E hE hEi x hx
  change (coordinateJacobian E x)ᵀ *
    ((coordinateJacobian E.symm (E x))ᵀ * g (E.symm (E x)) *
      coordinateJacobian E.symm (E x)) * coordinateJacobian E x=g x
  rw [E.left_inv hx]
  calc
    _ = (coordinateJacobian E.symm (E x)*coordinateJacobian E x)ᵀ *
        g x*(coordinateJacobian E.symm (E x)*coordinateJacobian E x) := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = g x := by rw [hJ]; simp

theorem actual_inverse_metric_pullback_of_source_agreement
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ 1 E E.source)
    (hEi : ContDiffOn ℝ 1 E.symm E.target)
    (M g : MetricField n) (hM : EqOn M (pullbackMetric g E) E.source) :
    EqOn (pullbackMetric M E.symm) g E.target := by
  intro x hx
  have h := hM (E.map_target hx)
  have hp :
      pullbackMetric M E.symm x=
        pullbackMetric (pullbackMetric g E) E.symm x := by
    unfold pullbackMetric
    rw [h]
    rfl
  exact hp.trans (actual_local_physical_inverse_metric_pullback
    E.symm hEi hE g hx)

end WeightedCalderon.GreenSource
