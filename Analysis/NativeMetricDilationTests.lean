module

public import NativeProductDilation
public import NativeMetricGreenSecondLaw
public import Proof.CalderonN.DilationHarmonic

/-! Exact all-product native metric test intertwining under spatial dilation, in BOTH variables. True scalar Laplacian covariance is used inside the metric region; actual native test supports give equality at every ambient point outside it. No tensor-only characterization or Green transport premise is used. Codex AI; pinned OpenAICalderon BSD-3-Clause metric calculus and independently reviewed actual native operators are reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_laplace_inverse_dilation
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (lam : ℝ) (hlam : lam ≠ 0) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : E) (hx : x ∈ S) :
    -laplace (dilatedMetric g lam) f (lam⁻¹ • x) =
      lam^2 * (-laplace g (fun t => f (lam⁻¹ • t)) x) := by
  have hmem : lam • (lam⁻¹ • x) ∈ (S : Set E) := by
    change x ∈ (S : Set E) at hx
    simpa only [smul_smul,mul_inv_cancel₀ hlam,one_smul] using hx
  have h := laplace_dilated S.isOpen hg
    (hf.comp (lam⁻¹ • ContinuousLinearMap.id ℝ E).contDiff).contDiffOn hmem
  change laplace (dilatedMetric g lam) (fun z => f (lam⁻¹ • (lam • z))) (lam⁻¹ • x) =
    lam^2 * laplace g (fun z => f (lam⁻¹ • z)) (lam • (lam⁻¹ • x)) at h
  simp only [smul_smul,inv_mul_cancel₀ hlam,mul_inv_cancel₀ hlam,one_smul] at h
  simpa only [neg_mul,mul_neg] using congrArg (fun t : ℝ => -t) h

theorem native_product_dilation_first_metric_test
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeProductDilationTestCLM S lam hlam
      (nativeFirstVariableMetricNegativeTestCLM hn (nativeDilatedDomain S lam)
        (nativeDilatedDomain S lam) (dilatedMetric g lam) (smoothMetric_dilated hg lam) Ψ) =
      lam^2 • nativeFirstVariableMetricNegativeTestCLM hn S S g hg
        (nativeProductDilationTestCLM S lam hlam Ψ) := by
  let A := nativeProductDilationTestCLM S lam hlam
    (nativeFirstVariableMetricNegativeTestCLM hn (nativeDilatedDomain S lam)
      (nativeDilatedDomain S lam) (dilatedMetric g lam) (smoothMetric_dilated hg lam) Ψ)
  let B := nativeFirstVariableMetricNegativeTestCLM hn S S g hg
    (nativeProductDilationTestCLM S lam hlam Ψ)
  ext z
  change A z = lam^2 * B z
  by_cases hz : z ∈ (nativeProductDomain S S : Set (E × E))
  · change nativeFirstVariableMetricNegativeTestCLM hn (nativeDilatedDomain S lam)
        (nativeDilatedDomain S lam) (dilatedMetric g lam) (smoothMetric_dilated hg lam)
          Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2) = lam^2 * B z
    rw [nativeFirstVariableMetricNegativeTestCLM_apply]
    change -laplace (dilatedMetric g lam) (fun t => Ψ (t,lam⁻¹ • z.2)) (lam⁻¹ • z.1) =
      lam^2 * nativeFirstVariableMetricNegativeTestCLM hn S S g hg
        (nativeProductDilationTestCLM S lam hlam Ψ) (z.1,z.2)
    rw [nativeFirstVariableMetricNegativeTestCLM_apply]
    exact native_laplace_inverse_dilation S g hg lam hlam
      (fun t => Ψ (t,lam⁻¹ • z.2))
      (Ψ.contDiff.comp (contDiff_id.prodMk contDiff_const)) z.1 hz.1
  · have hA : A z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (A.tsupport_subset h))
    have hB : B z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (B.tsupport_subset h))
    rw [hA,hB,mul_zero]

theorem native_product_dilation_second_metric_test
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) :
    nativeProductDilationTestCLM S lam hlam
      (nativeSecondVariableMetricNegativeTest hn (nativeDilatedDomain S lam)
        (dilatedMetric g lam) (smoothMetric_dilated hg lam) Ψ) =
      lam^2 • nativeSecondVariableMetricNegativeTest hn S g hg
        (nativeProductDilationTestCLM S lam hlam Ψ) := by
  unfold nativeSecondVariableMetricNegativeTest
  rw [nativeProductDilationTestCLM_swap,
    native_product_dilation_first_metric_test hn S g hg lam hlam,
    nativeProductDilationTestCLM_swap]
  ext z
  rfl

end WeightedCalderon.DistributionRegularity
end
