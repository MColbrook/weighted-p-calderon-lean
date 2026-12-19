module

public import BackgroundMetricHarmonic
public import ChartConormalDensity

/-! The literal linearized metric conormal of an actual nonlinear
background is (p-1) times its literal nonlinear flux, with the full
absolute chart Jacobian retained. This is the source boundary-data bridge,
not an assumed covariance or Cauchy-matching conclusion.
Author: Codex AI; all earlier DJ/metric and
Mathlib/PDEAtlas/OpenAICalderon attribution is retained in the imports. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem divergenceFlux_linearized_background (hn : 2 < n)
    (p : ℝ) (hp : 1 < p) (γ u : Space n → ℝ) (x : Space n)
    (hγ : 0 < γ x) (hu : gradient u x ≠ 0) (i : Fin n) :
    CalderonN.divergenceFlux (linearizedMetric p γ (gradient u)) u x i =
      (p-1) * flux p (γ x) (gradient u x) i := by
  have hflux : CalderonN.divergenceFlux (linearizedMetric p γ (gradient u)) u x i =
      conductivityFlux (linearizedConductivity p γ (gradient u)) u x i := by
    unfold CalderonN.divergenceFlux conductivityFlux
    apply Finset.sum_congr rfl
    intro j hj
    rw [divergenceCoeff_linearized hn p hp γ (gradient u) x hγ hu i j]
    rfl
  rw [hflux,conductivityFlux_linearized]
  exact congrArg (fun v : Space n ↦ v i) (fluxDerivative_background_all p (γ x) (gradient u x))

/-- Actual nonlinear flux density in a common original boundary chart. -/
def nonlinearChartConormalDensity (p : ℝ) (γ u : Space n → ℝ)
    (H : Space n → Space n) (i : Fin n) (y : Space n) : ℝ :=
  |(CalderonN.coordinateJacobian H y).det| *
    ∑ j : Fin n, (CalderonN.coordinateJacobian H y)⁻¹ i j *
      flux p (γ (H y)) (gradient u (H y)) j

 theorem chartConormal_linearized_background (hn : 2 < n)
    (p : ℝ) (hp : 1 < p) (γ u : Space n → ℝ)
    (H : Space n → Space n) (i : Fin n) (y : Space n)
    (hγ : 0 < γ (H y)) (hu : gradient u (H y) ≠ 0) :
    chartConormalDensity (linearizedMetric p γ (gradient u)) H u i y =
      (p-1) * nonlinearChartConormalDensity p γ u H i y := by
  let B : Fin n → ℝ := fun j ↦ (CalderonN.coordinateJacobian H y)⁻¹ i j
  change |(CalderonN.coordinateJacobian H y).det| *
      (∑ j : Fin n, B j * CalderonN.divergenceFlux (linearizedMetric p γ (gradient u)) u (H y) j) =
    (p-1) * (|(CalderonN.coordinateJacobian H y).det| *
      (∑ j : Fin n, B j * flux p (γ (H y)) (gradient u (H y)) j))
  have hs : (∑ j : Fin n, B j * CalderonN.divergenceFlux (linearizedMetric p γ (gradient u)) u (H y) j) =
      (p-1) * (∑ j : Fin n, B j * flux p (γ (H y)) (gradient u (H y)) j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [divergenceFlux_linearized_background hn p hp γ u (H y) hγ hu j]
    ring
  rw [hs]
  ring

end WeightedCalderon.ConductivityMetric
