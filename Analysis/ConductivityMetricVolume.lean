module

public import ConductivityGreenIdentity

/-!
# The actual metric volume and unchanged scalar Green kernel

The measure is Lebesgue measure restricted to the region, weighted by the
actual square root of the metric determinant. Theorems include genuine
integrability equivalence, the metric-volume Green law, and the source
conversion with the unchanged scalar kernel. Total Bochner integral
identities alone do not assert integrability or existence of a kernel.
Author: Codex AI. Uses Mathlib with-density measure
and integral theorems and the attributed OpenAICalderon metric definitions.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open MeasureTheory Set
open scoped ContDiff ENNReal

variable {n : ℕ} {Ω : Set (CalderonN.X n)}

set_option backward.isDefEq.respectTransparency false

def metricVolumeMeasure (Ω : Set (CalderonN.X n)) (g : CalderonN.MetricField n) :
    Measure (CalderonN.X n) :=
  (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (CalderonN.chartVolume g x))

theorem chartVolume_aemeasurable (hΩ : IsOpen Ω) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric Ω g) :
    AEMeasurable (CalderonN.chartVolume g) (volume.restrict Ω) :=
  (CalderonN.contDiffOn_det_of_entries hg.1).continuousOn.sqrt.aemeasurable hΩ.measurableSet

theorem integral_metricVolume (hΩ : IsOpen Ω) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric Ω g) (f : CalderonN.X n → ℝ) :
    (∫ x, f x ∂metricVolumeMeasure Ω g) =
      ∫ x in Ω, CalderonN.chartVolume g x * f x := by
  have hm := (chartVolume_aemeasurable hΩ g hg).ennreal_ofReal
  rw [metricVolumeMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall (fun x ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, CalderonN.chartVolume]

theorem integrable_metricVolume_iff (hΩ : IsOpen Ω) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric Ω g) (f : CalderonN.X n → ℝ) :
    Integrable f (metricVolumeMeasure Ω g) ↔
      Integrable (fun x ↦ CalderonN.chartVolume g x * f x) (volume.restrict Ω) := by
  have hm := (chartVolume_aemeasurable hΩ g hg).ennreal_ofReal
  rw [metricVolumeMeasure, integrable_withDensity_iff_integrable_smul₀' hm
    (Filter.Eventually.of_forall (fun x ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, CalderonN.chartVolume]

theorem kernel_metricVolume_eq_density_source (hΩ : IsOpen Ω) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric Ω g) (G : CalderonN.X n × CalderonN.X n → ℝ)
    (F : CalderonN.X n → ℝ) (x : CalderonN.X n) :
    (∫ y, G (x,y) * F y ∂metricVolumeMeasure Ω g) =
      ∫ y in Ω, G (x,y) * (CalderonN.chartVolume g y * F y) := by
  rw [integral_metricVolume hΩ g hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y ↦ by ring)

theorem greenGerm_metricVolume_law (hΩ : IsOpen Ω) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric Ω g) (G : CalderonN.X n × CalderonN.X n → ℝ)
    (hG : CalderonN.GreenGerm Ω g G) (y : CalderonN.X n) (hy : y ∈ Ω)
    (φ : CalderonN.X n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x, G (x,y) * (-CalderonN.laplace g φ x) ∂metricVolumeMeasure Ω g) = φ y := by
  rw [integral_metricVolume hΩ g hg]
  apply Eq.trans _ ((hG.2.2 y hy).2 φ hφ hφc hφΩ)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by unfold CalderonN.chartVolume; ring)

theorem greenGerm_of_metricVolume_law (hΩ : IsOpen Ω) (g : CalderonN.MetricField n)
    (hg : CalderonN.SmoothMetric Ω g) (G : CalderonN.X n × CalderonN.X n → ℝ)
    (hG : ContDiffOn ℝ ∞ G (CalderonN.OffDiagonal Ω))
    (hSym : ∀ q ∈ CalderonN.OffDiagonal Ω, G q = G (q.2,q.1))
    (hLoc : ∀ y ∈ Ω, LocallyIntegrableOn (fun x ↦ G (x,y)) Ω)
    (hWeak : ∀ y ∈ Ω, ∀ φ : CalderonN.X n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x, G (x,y) * (-CalderonN.laplace g φ x)
        ∂metricVolumeMeasure Ω g) = φ y) :
    CalderonN.GreenGerm Ω g G := by
  refine ⟨hG, hSym, fun y hy ↦ ⟨hLoc y hy, ?_⟩⟩
  intro φ hφ hφc hφΩ
  apply Eq.trans _ (hWeak y hy φ hφ hφc hφΩ)
  rw [integral_metricVolume hΩ g hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by unfold CalderonN.chartVolume; ring)

end WeightedCalderon.ConductivityMetric
