module
public import NativeMetricGreenHarmonic
public import RootFirstVariableMetricPointwise
public import NativeProductTestSwap
public import NativeDistributionRestriction

/-! Genuine restriction calculus for native product tests and Green equations.
All inclusions keep the SAME global test function. The full first-variable
metric operator and swap commute with those actual inclusions.
Codex AI; root actual metric-operator and swap proofs,
Mathlib native test inclusions/measure calculus (Apache-2.0) reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem native_test_inclusion_apply
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {O S : Opens M} (h : O ≤ S) (φ : 𝓓(O,ℝ)) (x : M) :
    (TestFunction.monoCLM ℝ φ : 𝓓(S,ℝ)) x = φ x := by
  simp only [TestFunction.monoCLM_apply,le_rfl,h,and_self,if_true]

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeProductDomain_mono {O S : Opens E} (h : O ≤ S) :
    nativeProductDomain O O ≤ nativeProductDomain S S :=
  fun _ hz => ⟨h hz.1,h hz.2⟩

theorem nativeOffDiagonalDomain_mono {O S : Opens E} (h : O ≤ S) :
    nativeOffDiagonalDomain O ≤ nativeOffDiagonalDomain S :=
  fun _ hz => ⟨h hz.1,h hz.2.1,hz.2.2⟩

theorem nativeFirstVariableMetricNegativeTestCLM_inclusion
    (hn : 0 < n) (O S : Opens E) (h : O ≤ S) (g : MetricField n)
    (hgO : SmoothMetric (O : Set E) g) (hgS : SmoothMetric (S : Set E) g)
    (Ψ : 𝓓(nativeProductDomain O O,ℝ)) :
    nativeFirstVariableMetricNegativeTestCLM hn S S g hgS
      ((TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) Ψ) =
      (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ))
        (nativeFirstVariableMetricNegativeTestCLM hn O O g hgO Ψ) := by
  have hP := nativeProductDomain_mono h
  have hΨ : (((TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
      𝓓(nativeProductDomain S S,ℝ)) Ψ) : E × E → ℝ) = Ψ :=
    funext (native_test_inclusion_apply hP Ψ)
  ext z
  rcases z with ⟨x,y⟩
  rw [nativeFirstVariableMetricNegativeTestCLM_apply,
    native_test_inclusion_apply hP,nativeFirstVariableMetricNegativeTestCLM_apply]
  rw [hΨ]

theorem nativeProductTestSwap_inclusion
    (O S : Opens E) (h : O ≤ S) (Ψ : 𝓓(nativeProductDomain O O,ℝ)) :
    nativeProductTestSwap S S ((TestFunction.monoCLM ℝ :
      𝓓(nativeProductDomain O O,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) Ψ) =
      (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain O O,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) (nativeProductTestSwap O O Ψ) := by
  ext z
  rw [nativeProductTestSwap_apply,native_test_inclusion_apply (nativeProductDomain_mono h),
    native_test_inclusion_apply (nativeProductDomain_mono h),nativeProductTestSwap_apply]

theorem native_product_diagonal_pairing_restrict
    (O S : Opens E) (h : O ≤ S) (w : E → ℝ)
    (Ψ : 𝓓(nativeProductDomain O O,ℝ)) :
    (∫ x, Ψ (x,x)*w x ∂volume.restrict (S : Set E)) =
      ∫ x, Ψ (x,x)*w x ∂volume.restrict (O : Set E) := by
  have hz : ∀ x, x ∉ (O : Set E) → Ψ (x,x)*w x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport
      (fun ht => hx (Ψ.tsupport_subset ht).1),zero_mul]
  have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict (S : Set E)) hz
  simpa only [Measure.restrict_restrict O.isOpen.measurableSet,
    Set.inter_eq_left.mpr h] using hi.symm

end WeightedCalderon.DistributionRegularity
end
