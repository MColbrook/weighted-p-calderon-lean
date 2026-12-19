module

public import ConductivityMetricNative
public import ActualGaugeAlgebra
public import GaugeCoordinates
public import TransformedGradient

/-!
# Actual metric isometry and matched backgrounds imply Euclidean conformality

The coordinate Jacobian is the actual Frechet derivative. The conductivity
pushforward and DJ rank-one substitution are both proved, then the actual
gradient chain rule discharges the background-vector relation from equality
of background germs. A local metric isometry and matching background germs
remain explicit inputs; their existence and boundary/interior Cauchy matching
are not inferred here. Author: Codex AI. Reuses the
attributed metric pullback, actual gradient-chain and tensor algebra proofs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient Topology

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

def metricGaugeScaleSquared (p : ℝ) (γs γt : Space n → ℝ)
    (asrc atgt : Space n → Space n) (F : Space n → Space n) (x : Space n) : ℝ :=
  (γt (F x) * ‖atgt (F x)‖ ^ (p - 2)) /
    (|(CalderonN.coordinateJacobian F x).det|⁻¹ * (γs x * ‖asrc x‖ ^ (p - 2)))

set_option maxHeartbeats 1500000 in
theorem linearized_metric_pullback_conformal (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (γs γt : Space n → ℝ) (asrc atgt : Space n → Space n) (F : Space n → Space n)
    (x : Space n) (hγs : 0 < γs x) (hγt : 0 < γt (F x))
    (hasrc : asrc x ≠ 0) (hatgt : atgt (F x) ≠ 0)
    (hJ : (CalderonN.coordinateJacobian F x).det ≠ 0)
    (hchain : asrc x = (fderiv ℝ F x).adjoint (atgt (F x)))
    (hmetric : linearizedMetric p γs asrc x =
      CalderonN.pullbackMetric (linearizedMetric p γt atgt) F x) :
    0 < metricGaugeScaleSquared p γs γt asrc atgt F x ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        metricGaugeScaleSquared p γs γt asrc atgt F x • (1 : CalderonN.Mat n) := by
  let D := fderiv ℝ F x
  let q := |(CalderonN.coordinateJacobian F x).det|⁻¹
  have hq : 0 < q := inv_pos.mpr (abs_pos.mpr hJ)
  have hpushed := conductivity_pushforward_of_metric_pullback hn
    (linearizedConductivity p γs asrc) (linearizedConductivity p γt atgt) F x
    (linearizedConductivity_posDef p hp γs asrc x hγs hasrc)
    (linearizedConductivity_posDef p hp γt atgt (F x) hγt hatgt) hJ hmetric
  rw [linearizedConductivity_eq_coordinateMatrix, linearizedConductivity_eq_coordinateMatrix] at hpushed
  change CalderonN.coordinateMatrix (fluxDerivative p (γt (F x)) (atgt (F x))) =
    q • (CalderonN.coordinateMatrix D * CalderonN.coordinateMatrix (fluxDerivative p (γs x) (asrc x)) *
      (CalderonN.coordinateMatrix D)ᵀ) at hpushed
  have htensor := fluxDerivative_pushforward_of_matrix p (γt (F x)) (γs x) q D
    (atgt (F x)) (asrc x) hpushed
  have hchain' : asrc x = D.adjoint (atgt (F x)) := hchain
  have hnonzero : D.adjoint (atgt (F x)) ≠ 0 := by rwa [← hchain']
  have htensor' : ∀ v : Space n, fluxDerivative p (γt (F x)) (atgt (F x)) v =
      q • D (fluxDerivative p (γs x) (D.adjoint (atgt (F x))) (D.adjoint v)) := by
    simpa only [← hchain'] using htensor
  have hconf := actual_fluxDerivative_pushforward_conformal p (γt (F x)) (γs x) q hp hγt hγs hq
    D (atgt (F x)) hatgt hnonzero htensor'
  rw [← hchain'] at hconf
  change 0 < metricGaugeScaleSquared p γs γt asrc atgt F x ∧
    ∀ v : Space n, D (D.adjoint v) = metricGaugeScaleSquared p γs γt asrc atgt F x • v at hconf
  refine ⟨hconf.1, ?_⟩
  have he : D.comp D.adjoint =
      metricGaugeScaleSquared p γs γt asrc atgt F x • ContinuousLinearMap.id ℝ (Space n) := by
    apply ContinuousLinearMap.ext
    intro v
    exact hconf.2 v
  have hm := congrArg CalderonN.coordinateMatrix he
  simpa only [CalderonN.coordinateMatrix_comp, coordinateMatrix_adjoint, coordinateMatrix_smul,
    CalderonN.coordinateMatrix_id, CalderonN.coordinateJacobian, D] using hm

set_option maxHeartbeats 1500000 in
theorem background_metric_pullback_conformal (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (γs γt us ut : Space n → ℝ) (F : Space n → Space n) (x : Space n)
    (hγs : 0 < γs x) (hγt : 0 < γt (F x))
    (hgs : gradient us x ≠ 0) (hgt : gradient ut (F x) ≠ 0)
    (hF : DifferentiableAt ℝ F x) (hut : DifferentiableAt ℝ ut (F x))
    (hmatch : us =ᶠ[𝓝 x] fun y ↦ ut (F y))
    (hJ : (CalderonN.coordinateJacobian F x).det ≠ 0)
    (hmetric : linearizedMetric p γs (gradient us) x =
      CalderonN.pullbackMetric (linearizedMetric p γt (gradient ut)) F x) :
    ∃ scale : ℝ, 0 < scale ∧
      CalderonN.coordinateJacobian F x * (CalderonN.coordinateJacobian F x)ᵀ =
        scale ^ 2 • (1 : CalderonN.Mat n) := by
  have hchain : gradient us x = (fderiv ℝ F x).adjoint (gradient ut (F x)) :=
    hmatch.gradient_eq.trans (Profile.gradient_comp_fderiv_adjoint F ut x hF hut)
  obtain ⟨hμ, hM⟩ := linearized_metric_pullback_conformal hn p hp γs γt (gradient us) (gradient ut)
    F x hγs hγt hgs hgt hJ hchain hmetric
  refine ⟨Real.sqrt (metricGaugeScaleSquared p γs γt (gradient us) (gradient ut) F x),
    Real.sqrt_pos.mpr hμ, ?_⟩
  simpa only [Real.sq_sqrt hμ.le] using hM

end WeightedCalderon.ConductivityMetric
