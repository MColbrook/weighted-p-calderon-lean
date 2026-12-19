module

public import LocalMetricPullback

/-!
# Actual conormal densities under true coordinate pullback

The full absolute Jacobian factor and metric-volume density are retained.
The literal conormal row of the pulled-back metric/function is proved equal
to the original metric flux transformed by the true inverse Jacobian.
No coordinate/conormal covariance certificate is assumed. Author: Codex AI
Codex AI. Reuses the attributed OpenAICalderon actual Piola
metric-flux formula and pinned Mathlib coordinate algebra.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

def chartConormalDensity (g : CalderonN.MetricField n)
    (F : CalderonN.X n → CalderonN.X n) (u : CalderonN.X n → ℝ)
    (i : Fin n) (y : CalderonN.X n) : ℝ :=
  |(CalderonN.coordinateJacobian F y).det| *
    ∑ j : Fin n, (CalderonN.coordinateJacobian F y)⁻¹ i j * CalderonN.divergenceFlux g u (F y) j

theorem divergenceFlux_pullback_eq_chartConormal
    (g : CalderonN.MetricField n) (F : CalderonN.X n → CalderonN.X n)
    (u : CalderonN.X n → ℝ) (i : Fin n) (y : CalderonN.X n)
    (hF : DifferentiableAt ℝ F y) (hu : DifferentiableAt ℝ u (F y))
    (hJ : (CalderonN.coordinateJacobian F y).det ≠ 0) :
    CalderonN.divergenceFlux (CalderonN.pullbackMetric g F) (u ∘ F) y i =
      chartConormalDensity g F u i y := by
  have hvec := CalderonN.metricFluxVector_pullbackMetric (g := g) hF hu hJ
  have hc := congrArg (fun v : CalderonN.X n ↦ v i) hvec
  simpa only [CalderonN.metricFluxVector,PiLp.smul_apply,smul_eq_mul,chartConormalDensity,
    Matrix.mulVec,dotProduct] using hc

end WeightedCalderon.ConductivityMetric
