module
public import PhysicalComplexResidualL2

/-! Actual canonical matrix source/L2 conversion of the proved physical
metric trial residual. The density constant and finite volume factor are
constructed from the source before all trials/scales. Generic conversion
statements expose their metric residual input; SourcePhysicalLayerTrials
has already proved that estimate from the actual domain/metric/profile.
No conductivity metric identity, bounded density or L2 forcing certificate
is inserted. n>2, positive h and M>0 remain explicit where required.
New Codex AI; prior attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ENNReal ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem exists_matrix_metric_forcing_residual_transfer
    (D : SmoothBoundedDomain n) (hn : 2 < n) (A : CalderonN.MetricField n)
    (hA : CalderonN.SmoothMetric univ A) :
    ∃ R : ℝ,0 ≤ R ∧ ∀ (φ : 𝓓((⊤ : Opens (Space n)),ℂ)) (M : ℕ) (h C : ℝ),
      (∀ x∈(D.carrier : Set (Space n)),‖(h : ℂ)^2 *
        (⟨-CalderonN.laplace (conductivityMetricField A) (physicalComplexTrialComponent φ Complex.reCLM).toFun x,
          -CalderonN.laplace (conductivityMetricField A) (physicalComplexTrialComponent φ Complex.imCLM).toFun x⟩ : ℂ)‖ ≤ C*h^(M+1)) →
      ∀ x∈(D.carrier : Set (Space n)),‖(h : ℂ)^2 *
        (⟨matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.reCLM) x,
          matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.imCLM) x⟩ : ℂ)‖ ≤ R*C*h^(M+1) := by
  obtain ⟨R,hR,hρ⟩ := exists_source_matrix_metric_density_bound D A hA
  refine ⟨R,hR,?_⟩
  intro φ M h C hRes x hx
  let ρ := CalderonN.chartVolume (conductivityMetricField A) x
  let q : ℂ := ⟨-CalderonN.laplace (conductivityMetricField A) (physicalComplexTrialComponent φ Complex.reCLM).toFun x,
    -CalderonN.laplace (conductivityMetricField A) (physicalComplexTrialComponent φ Complex.imCLM).toFun x⟩
  have hPair : (⟨matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.reCLM) x,
      matrixBoundaryForcing A hA (physicalComplexTrialComponent φ Complex.imCLM) x⟩ : ℂ)=(ρ : ℂ)*q := by
    rw [matrixBoundaryForcing_eq_metric_negative_laplace hn A hA,
      matrixBoundaryForcing_eq_metric_negative_laplace hn A hA]
    simp [ρ,q,Complex.ext_iff]
  calc
    _ = ‖(ρ : ℂ)*((h : ℂ)^2*q)‖ := by rw [hPair];congr 1;ring
    _ = |ρ| * ‖(h : ℂ)^2*q‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ R*(C*h^(M+1)) := mul_le_mul (hρ x hx) (hRes x hx) (norm_nonneg _) hR
    _ = _ := by ring

theorem exists_matrix_metric_forcing_L2_residual_transfer
    (D : SmoothBoundedDomain n) (hn : 2 < n) (A : CalderonN.MetricField n)
    (hA : CalderonN.SmoothMetric univ A) :
    ∃ E : ℝ,0 ≤ E ∧ ∀ (φ : 𝓓((⊤ : Opens (Space n)),ℂ)) (C : ℝ),0 ≤ C →
      ∀ (M : ℕ),0 < M → ∀ (h : ℝ),0 < h →
      (∀ x∈(D.carrier : Set (Space n)),‖(h : ℂ)^2 *
        (⟨-CalderonN.laplace (conductivityMetricField A) (physicalComplexTrialComponent φ Complex.reCLM).toFun x,
          -CalderonN.laplace (conductivityMetricField A) (physicalComplexTrialComponent φ Complex.imCLM).toFun x⟩ : ℂ)‖ ≤ C*h^(M+1)) →
      ‖matrixBoundaryForcingLp (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.reCLM)‖ ≤ E*C*h^(M-1) ∧
      ‖matrixBoundaryForcingLp (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.imCLM)‖ ≤ E*C*h^(M-1) := by
  let μ := SobolevSpace.domainMeasure n (D.carrier : Set (Space n))
  letI := isFiniteMeasure_domainMeasure_of_isBounded D.bounded
  obtain ⟨R,hR,hTransfer⟩ := exists_matrix_metric_forcing_residual_transfer D hn A hA
  let mass : ℝ := (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal⁻¹)
  have hmass : 0 ≤ mass := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  refine ⟨mass*R,mul_nonneg hmass hR,?_⟩
  intro φ C hC M hM h hh hRes
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.reCLM)
  let G := matrixBoundaryForcingLp (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.imCLM)
  have hMem : ∀ᵐ x ∂μ,x∈(D.carrier : Set (Space n)) := by
    exact ae_restrict_mem D.carrier.isOpen.measurableSet
  have hAE : ∀ᵐ x ∂μ,‖(h : ℂ)^2 * (⟨F x,G x⟩ : ℂ)‖ ≤ (R*C)*h^(M+1) := by
    filter_upwards [matrixBoundaryForcingLp_ae (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.reCLM),
      matrixBoundaryForcingLp_ae (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.imCLM),hMem] with x hxF hxG hx
    change ‖(h : ℂ)^2 * (⟨matrixBoundaryForcingLp (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.reCLM) x,
      matrixBoundaryForcingLp (D.carrier : Set (Space n)) A hA (physicalComplexTrialComponent φ Complex.imCLM) x⟩ : ℂ)‖ ≤ _
    rw [hxF,hxG]
    exact hTransfer φ M h C hRes x hx
  have hL := physical_L2_bounds_of_scaled_complex_residual μ F G (mul_nonneg hR hC) hM hh hAE
  constructor
  · simpa only [mass,mul_assoc] using hL.1
  · simpa only [mass,mul_assoc] using hL.2

end WeightedCalderon.GreenSource
