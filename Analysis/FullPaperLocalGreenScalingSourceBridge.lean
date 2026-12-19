module
public import production_contract_full.LocalGreenScalingVocabulary
public import FullPaperLocalGreenGaugeSourceBridge
public import NativeMetricGreenLocalSingularity
public import NativeMetricGreenCenteredSingularity
public import NativeMetricGreenDilationDomain
/-! Full-derivative pullback, LF scaling and distribution-data bridges.
Codex AI; pinned attributed source calculus is reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Distributions Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pullbackMetric_eq_source {n : ℕ} [NeZero n]
    (g : MatrixField n) (F : Space n→Space n) :
    pullbackMetric g F = CalderonN.pullbackMetric g F := by
  funext x
  let J : Matrix (Fin n) (Fin n) ℝ := fun i j => fderiv ℝ F x (coordinateAxis j) i
  have hJ : J =
      CalderonN.coordinateJacobian F x := by
    ext i j
    exact (CalderonN.coordinateMatrix_apply (fderiv ℝ F x) i j).symm
  change J.transpose * g (F x) * J =
    (CalderonN.coordinateJacobian F x).transpose * g (F x) *
      CalderonN.coordinateJacobian F x
  rw [hJ]

theorem secondMetricNegativeTest_eq_source {n : ℕ} (hn : 0<n)
    (S : Opens (Space n)) (g : MatrixField n)
    (hg : SmoothPositiveMatrix (S : Set (Space n)) g) (Ψ : ProductTest S) :
    secondMetricNegativeTest S g Ψ =
      nativeSecondVariableMetricNegativeTest hn S g hg Ψ := by
  unfold secondMetricNegativeTest nativeSecondVariableMetricNegativeTest
  rw [productTestSwap_eq_source,firstMetricNegativeTest_eq_source hn S g hg,
    productTestSwap_eq_source]

theorem dilatedDomain_eq_source {n : ℕ} (S : Opens (Space n)) (lam : ℝ) :
    dilatedDomain S lam = nativeDilatedDomain S lam := rfl

theorem dilatedMetric_eq_source {n : ℕ} (g : MatrixField n) (lam : ℝ) :
    dilatedMetric g lam = CalderonN.dilatedMetric g lam := rfl

theorem dilatedKernel_eq_source {n : ℕ} (G : Space n×Space n→ℝ) (lam : ℝ) :
    dilatedKernel G lam = CalderonN.dilatedGreen G lam := rfl

theorem productDilationTestCLM_eq_source {n : ℕ} (S : Opens (Space n))
    (lam : ℝ) (hlam : lam≠0) :
    productDilationTestCLM S lam = nativeProductDilationTestCLM S lam hlam := by
  classical
  have hex : ∃ L :
      𝓓(productDomain (dilatedDomain S lam),ℝ) →L[ℝ] 𝓓(productDomain S,ℝ),
      ∀ Ψ z,L Ψ z=Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2) :=
    ⟨nativeProductDilationTestCLM S lam hlam,fun _ _ => rfl⟩
  unfold productDilationTestCLM
  rw [dif_pos hex]
  ext Ψ z
  exact Classical.choose_spec hex Ψ z

theorem dilatedProductDistribution_eq_source {n : ℕ}
    (S : Opens (Space n)) (T : 𝓓'(productDomain S,ℝ))
    (lam : ℝ) (hlam : lam≠0) :
    dilatedProductDistribution S T lam =
      nativeDilatedProductDistribution S T lam hlam := by
  unfold dilatedProductDistribution nativeDilatedProductDistribution
  rw [productDilationTestCLM_eq_source S lam hlam]

theorem unitSphereArea_eq_source (n : ℕ) :
    unitSphereArea n = PDE.Analysis.unitSphereArea n := rfl

theorem metricGreenData_first_law_source {n : ℕ} (hn : 0<n)
    (S : Opens (Space n)) (g : MatrixField n)
    (hg : SmoothPositiveMatrix (S : Set (Space n)) g)
    (G : Space n×Space n→ℝ) (T : 𝓓'(productDomain S,ℝ))
    (hData : MetricGreenData S g G T) :
    ∀ Ψ : ProductTest S,
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x,Ψ (x,x)*CalderonN.chartVolume g x
          ∂volume.restrict (S : Set (Space n)) := by
  intro Ψ
  simpa only [firstMetricNegativeTest_eq_source hn S g hg,metricDensity_eq_source,domainMeasure] using hData.1 Ψ

theorem metricGreenData_symmetry_source {n : ℕ}
    (S : Opens (Space n)) (g : MatrixField n)
    (G : Space n×Space n→ℝ) (T : 𝓓'(productDomain S,ℝ))
    (hData : MetricGreenData S g G T) :
    ∀ Ψ : ProductTest S,T Ψ=T (nativeProductTestSwap S S Ψ) := by
  intro Ψ
  exact (hData.2.1 Ψ).trans (congrArg T (productTestSwap_eq_source S Ψ))

end PalomarPaper
end
