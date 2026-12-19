module

public import ConductivityMetricSmooth

/-!
# Actual conductivity energy and Green law in the constructed metric

The Riemannian density is retained in both formulas. The Green-law bridge
starts from a literal conductivity distributional integral identity and
proves the metric GreenGerm identity; it assumes no metric identification
or NativeInverseRegularity certificate. It is not a Green-kernel existence
theorem. Author: Codex AI; metric definitions and
calculus reuse the attributed OpenAICalderon selected port.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {Ω : Set (CalderonN.X n)}

set_option backward.isDefEq.respectTransparency false

def metricEnergyPairing (g : CalderonN.MetricField n) (x u v : CalderonN.X n) : ℝ :=
  CalderonN.chartVolume g x * (∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j * u j * v i)

theorem metricEnergyPairing_eq_divergenceCoeff (g : CalderonN.MetricField n) (x u v : CalderonN.X n) :
    metricEnergyPairing g x u v =
      ∑ i : Fin n, ∑ j : Fin n, CalderonN.divergenceCoeff g x i j * u j * v i := by
  unfold metricEnergyPairing
  simp only [Finset.mul_sum, CalderonN.divergenceCoeff, mul_assoc]

theorem metricEnergyPairing_conductivity (hn : 2 < n) (A : CalderonN.MetricField n)
    (x u v : CalderonN.X n) (hA : (A x).PosDef) :
    metricEnergyPairing (conductivityMetricField A) x u v =
      ∑ i : Fin n, ∑ j : Fin n, A x i j * u j * v i := by
  rw [metricEnergyPairing_eq_divergenceCoeff]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have he := congrArg (fun M : CalderonN.Mat n ↦ M i j) (density_inverse_eq_conductivity hn (A x) hA)
  change Real.sqrt (conductivityMetric (A x)).det * (conductivityMetric (A x))⁻¹ i j * u j * v i = _
  simpa only [Matrix.smul_apply, smul_eq_mul] using congrArg (fun t : ℝ ↦ t * u j * v i) he

set_option maxHeartbeats 1500000 in
theorem greenGerm_of_conductivity_integral_identity (hn : 2 < n) (hΩ : IsOpen Ω)
    (A : CalderonN.MetricField n)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef)
    (G : CalderonN.X n × CalderonN.X n → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal Ω))
    (hSym : ∀ q ∈ CalderonN.OffDiagonal Ω, G q = G (q.2,q.1))
    (hLoc : ∀ y ∈ Ω, LocallyIntegrableOn (fun x ↦ G (x,y)) Ω)
    (hWeak : ∀ y ∈ Ω, ∀ φ : CalderonN.X n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x in Ω, G (x,y) * (-conductivityDivergence A φ x)) = φ y) :
    CalderonN.GreenGerm Ω (conductivityMetricField A) G := by
  refine ⟨hG, hSym, fun y hy ↦ ⟨hLoc y hy, ?_⟩⟩
  intro φ hφ hφc hφΩ
  apply Eq.trans _ (hWeak y hy φ hφ hφc hφΩ)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hd := volume_mul_laplace_conductivity hn hΩ A hA hPos φ hφ.contDiffOn hx
  calc
    _ = G (x,y) * (-(CalderonN.chartVolume (conductivityMetricField A) x *
        CalderonN.laplace (conductivityMetricField A) φ x)) := by
      change G (x,y) * (-CalderonN.laplace (conductivityMetricField A) φ x) *
        CalderonN.chartVolume (conductivityMetricField A) x = _
      ring
    _ = _ := by rw [hd]

end WeightedCalderon.ConductivityMetric
