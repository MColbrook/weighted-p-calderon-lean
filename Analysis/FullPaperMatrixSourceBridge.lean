module
public import production_contract_full.MatrixKernelVocabulary
public import ActualNativeDirichletGreenFullComparison
public import LinearizedConductivityMetric
public import ConductivityMetricVolume
public import BoundaryJoinedRegular
public import TensorSquareRoot
/-! Literal pure/native matrix and metric interoperability. No result is
replaced by a certificate. Codex AI; actual derivative,
matrix-coordinate and metric-divergence formulas are the attributed sources. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory
open scoped ContDiff InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smoothPositiveMatrix_iff_source {n : ℕ} (U : Set (Space n)) (A : MatrixField n) :
    SmoothPositiveMatrix U A ↔ CalderonN.SmoothMetric U A := Iff.rfl

theorem fluxDerivative_eq_source {n : ℕ} (p γ : ℝ) (a : Space n) :
    fluxDerivative p γ a = WeightedCalderon.fluxDerivative p γ a := rfl

theorem linearizedConductivity_eq_source {n : ℕ} (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n) :
    linearizedConductivity p γ a =
      ConductivityMetric.linearizedConductivity p γ a := rfl

theorem linearizedSqrtAction_eq_source {n : ℕ} (p γ : ℝ) (a v : Space n) :
    linearizedSqrtAction p γ a v = WeightedCalderon.tensorSqrtAction p γ a v := rfl

theorem boundaryJoinedRegular_eq_source {n : ℕ} (Ω : Set (Space n))
    (a : Space n → Space n) (Γ : Set (Space n)) :
    boundaryJoinedRegular Ω a Γ = Accessibility.boundaryJoinedRegular Ω a Γ := rfl

theorem matrixOperator_eq_source {n : ℕ} (A : MatrixField n)
    (φ : Space n → ℝ) (x : Space n) :
    matrixOperator A φ x = CalderonN.Elliptic.Lop (fun i j y => A y i j) φ x := rfl

theorem offDiagonal_eq_source {n : ℕ} (U : Set (Space n)) :
    offDiagonal U = CalderonN.OffDiagonal U := rfl

theorem productDomain_eq_source {n : ℕ} (Ω : TopologicalSpace.Opens (Space n)) :
    productDomain Ω = DistributionRegularity.nativeProductDomain Ω Ω := rfl

theorem metricDensity_eq_source {n : ℕ} (g : MatrixField n) :
    metricDensity g = CalderonN.chartVolume g := rfl

theorem metricVolumeMeasure_eq_source {n : ℕ} (U : Set (Space n)) (g : MatrixField n) :
    metricVolumeMeasure U g = ConductivityMetric.metricVolumeMeasure U g := rfl

theorem metricConductivity_eq_source {n : ℕ} (g : MatrixField n) :
    metricConductivity g = CalderonN.divergenceCoeff g := rfl

theorem conductivityMetric_eq_source {n : ℕ} (A : MatrixField n) :
    conductivityMetric A = ConductivityMetric.conductivityMetricField A := rfl

theorem metricKernelDistribution_eq_source {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (g : MatrixField n)
    (K : Space n × Space n → ℝ) :
    metricKernelDistribution Ω g K =
      DistributionRegularity.actualMetricGreenKernelDistribution Ω g K := rfl

theorem metricLaplace_eq_source {n : ℕ}
    (U : Set (Space n)) (hU : IsOpen U) (g : MatrixField n)
    (hg : SmoothPositiveMatrix U g) (φ : Space n → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ U) (x : Space n) (hx : x∈U) :
    metricLaplace g φ x = CalderonN.laplace g φ x := by
  have hρ : CalderonN.chartVolume g x ≠ 0 :=
    (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'
  have hd := CalderonN.chartVolume_mul_laplace_eq_divergence hU hg hφ hx
  change CalderonN.chartVolume g x * CalderonN.laplace g φ x =
    CalderonN.Elliptic.Lop (fun i j y => CalderonN.divergenceCoeff g y i j) φ x at hd
  change (CalderonN.chartVolume g x)⁻¹ *
    CalderonN.Elliptic.Lop (fun i j y => CalderonN.divergenceCoeff g y i j) φ x =
      CalderonN.laplace g φ x
  rw [←hd]
  field_simp [hρ]

end PalomarPaper
end
