module

public import ConductivityMetricSmooth
public import LinearizedWeakForm

/-!
# The actual smooth metric of the Frechet linearized p-Laplace tensor

The matrix is the actual action of DJ on coordinate basis vectors.
Positive definiteness follows from the proved positive actual derivative,
and smoothness from the actual noncritical smooth coefficient theorem.
No metric, determinant positivity or operator identification is supplied
as a certificate. Author: Codex AI. Tensor coefficient
and weak-form API reused from Codex AI; matrix/calculus
proofs reuse Mathlib and the separately attributed OpenAICalderon port.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open scoped InnerProductSpace ContDiff
open WeightedCalderon.WeakProblem WeightedCalderon.LinearizedLocal

variable {n : ℕ} {Ω : Set (Space n)}

set_option backward.isDefEq.respectTransparency false

def linearizedConductivity (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n) : CalderonN.MetricField n :=
  fun x i j ↦ coefficient p γ a i j x

theorem linearizedConductivity_posDef (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n) (x : Space n)
    (hγ : 0 < γ x) (ha : a x ≠ 0) : (linearizedConductivity p γ a x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact coefficient_symmetric p γ a j i x
  · intro ξ hξ
    let v : Space n := WithLp.toLp 2 ξ
    have hv : v ≠ 0 := by
      intro hz
      apply hξ
      exact congrArg WithLp.ofLp hz
    have hq : 0 < ∑ i : Fin n, ∑ j : Fin n, coefficient p γ a i j x * ξ j * ξ i := by
      rw [coefficient_quadratic]
      exact fluxDerivative_positive p (γ x) hp hγ (a x) v ha hv
    apply hq.trans_eq
    simp only [linearizedConductivity, Matrix.mulVec, dotProduct, Finset.mul_sum, star_trivial]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

def linearizedMetric (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n) : CalderonN.MetricField n :=
  conductivityMetricField (linearizedConductivity p γ a)

theorem smoothMetric_linearized (hΩ : IsOpen Ω) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ ∞ γ Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (hγpos : ∀ x ∈ Ω, 0 < γ x) (hne : ∀ x ∈ Ω, a x ≠ 0) :
    CalderonN.SmoothMetric Ω (linearizedMetric p γ a) :=
  smoothMetric_conductivity (linearizedConductivity p γ a)
    (fun i j ↦ coefficient_contDiffOn Ω hΩ p γ a hγ ha hne i j)
    (fun x hx ↦ linearizedConductivity_posDef p hp γ a x (hγpos x hx) (hne x hx))

theorem divergenceCoeff_linearized (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n) (x : Space n)
    (hγ : 0 < γ x) (ha : a x ≠ 0) (i j : Fin n) :
    CalderonN.divergenceCoeff (linearizedMetric p γ a) x i j = coefficient p γ a i j x := by
  have he := congrArg (fun M : CalderonN.Mat n ↦ M i j)
    (density_inverse_eq_conductivity hn (linearizedConductivity p γ a x)
      (linearizedConductivity_posDef p hp γ a x hγ ha))
  simpa only [CalderonN.divergenceCoeff, linearizedMetric, conductivityMetricField,
    CalderonN.chartVolume, Matrix.smul_apply, smul_eq_mul, linearizedConductivity] using he

theorem linearized_metric_energy_eq_tensor (hn : 2 < n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n) (x u v : Space n)
    (hγ : 0 < γ x) (ha : a x ≠ 0) :
    (∑ i : Fin n, ∑ j : Fin n,
      CalderonN.divergenceCoeff (linearizedMetric p γ a) x i j * u j * v i) =
        ⟪fluxDerivative p (γ x) (a x) u, v⟫_ℝ := by
  simp_rw [divergenceCoeff_linearized hn p hp γ a x hγ ha]
  exact matrix_bilinear _ u v

end WeightedCalderon.ConductivityMetric
