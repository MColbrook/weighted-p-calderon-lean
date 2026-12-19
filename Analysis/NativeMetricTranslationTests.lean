module
public import NativeProductTranslation
public import NativeMetricGreenSecondLaw
public import Proof.CalderonN.DilationHarmonic
/-! Exact metric and all-product native test translation in both variables.
Actual coordinate derivatives commute with translation, including their total
nondifferentiable convention. No metric covariance certificate is assumed.
Codex AI; pinned attributed OpenAICalderon BSD-3-Clause definitions
and Mathlib Apache-2.0 fderiv translation calculus are reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeTranslatedMetric (g : MetricField n) (a : E) (x : E) := g (x+a)

theorem smoothMetric_nativeTranslated {S : Opens E} {g : MetricField n}
    (hg : SmoothMetric (S : Set E) g) (a : E) :
    SmoothMetric (nativeTranslatedDomain S a : Set E) (nativeTranslatedMetric g a) :=
  ⟨fun i j => (hg.1 i j).comp (contDiff_id.add contDiff_const).contDiffOn
    (fun _ hx => hx),fun x hx => hg.2 (x+a) hx⟩

theorem coordDeriv_translation (f : E → ℝ) (a : E) (i : Fin n) (y : E) :
    coordDeriv i (fun z => f (z+a)) y = coordDeriv i f (y+a) := by
  simp only [coordDeriv,fderiv_comp_add_right]

theorem hessian_translation (f : E → ℝ) (a : E) (y : E) :
    hessian (fun z => f (z+a)) y = hessian f (y+a) := by
  ext i j
  change coordDeriv i (coordDeriv j (fun z => f (z+a))) y =
    coordDeriv i (coordDeriv j f) (y+a)
  have he : coordDeriv j (fun z => f (z+a)) = fun z => coordDeriv j f (z+a) :=
    funext (coordDeriv_translation f a j)
  rw [he,coordDeriv_translation]

theorem christoffel_nativeTranslated (g : MetricField n) (a y : E) (k i j : Fin n) :
    christoffel (nativeTranslatedMetric g a) y k i j = christoffel g (y+a) k i j := by
  have hp (i j k : Fin n) :
      coordDeriv i (fun z => g (z+a) j k) y = coordDeriv i (fun z => g z j k) (y+a) :=
    coordDeriv_translation (fun z => g z j k) a i y
  simp only [christoffel,nativeTranslatedMetric,hp]

theorem laplace_nativeTranslated (g : MetricField n) (f : E → ℝ) (a y : E) :
    laplace (nativeTranslatedMetric g a) (fun z => f (z+a)) y = laplace g f (y+a) := by
  change (∑ i, ∑ j, (g (y+a))⁻¹ i j *
    (hessian (fun z => f (z+a)) y i j -
      ∑ k, christoffel (nativeTranslatedMetric g a) y k i j *
        coordDeriv k (fun z => f (z+a)) y)) = _
  rw [hessian_translation]
  simp only [laplace,christoffel_nativeTranslated,coordDeriv_translation,hessian]

theorem native_laplace_inverse_translation (g : MetricField n) (a : E)
    (f : E → ℝ) (x : E) :
    -laplace (nativeTranslatedMetric g a) f (x-a) =
      -laplace g (fun t => f (t-a)) x := by
  have h := laplace_nativeTranslated g (fun t => f (t-a)) a (x-a)
  simp only [add_sub_cancel_right,sub_add_cancel] at h
  exact congrArg (fun t : ℝ => -t) h

theorem native_product_translation_first_metric_test
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeProductTranslationTestCLM S a
      (nativeFirstVariableMetricNegativeTestCLM hn (nativeTranslatedDomain S a)
        (nativeTranslatedDomain S a) (nativeTranslatedMetric g a)
        (smoothMetric_nativeTranslated hg a) Ψ) =
      nativeFirstVariableMetricNegativeTestCLM hn S S g hg
        (nativeProductTranslationTestCLM S a Ψ) := by
  let A := nativeProductTranslationTestCLM S a
    (nativeFirstVariableMetricNegativeTestCLM hn (nativeTranslatedDomain S a)
      (nativeTranslatedDomain S a) (nativeTranslatedMetric g a)
      (smoothMetric_nativeTranslated hg a) Ψ)
  let B := nativeFirstVariableMetricNegativeTestCLM hn S S g hg
    (nativeProductTranslationTestCLM S a Ψ)
  ext z
  change A z = B z
  by_cases hz : z ∈ (nativeProductDomain S S : Set (E × E))
  · change nativeFirstVariableMetricNegativeTestCLM hn (nativeTranslatedDomain S a)
      (nativeTranslatedDomain S a) (nativeTranslatedMetric g a)
      (smoothMetric_nativeTranslated hg a) Ψ (z.1-a,z.2-a) = B z
    rw [nativeFirstVariableMetricNegativeTestCLM_apply]
    change -laplace (nativeTranslatedMetric g a) (fun t => Ψ (t,z.2-a)) (z.1-a) =
      nativeFirstVariableMetricNegativeTestCLM hn S S g hg
        (nativeProductTranslationTestCLM S a Ψ) (z.1,z.2)
    rw [nativeFirstVariableMetricNegativeTestCLM_apply]
    exact native_laplace_inverse_translation g a (fun t => Ψ (t,z.2-a)) z.1
  · have hA : A z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (A.tsupport_subset h))
    have hB : B z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (B.tsupport_subset h))
    rw [hA,hB]

theorem native_product_translation_second_metric_test
    (hn : 0 < n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (a : E)
    (Ψ : 𝓓(nativeProductDomain (nativeTranslatedDomain S a) (nativeTranslatedDomain S a),ℝ)) :
    nativeProductTranslationTestCLM S a
      (nativeSecondVariableMetricNegativeTest hn (nativeTranslatedDomain S a)
        (nativeTranslatedMetric g a) (smoothMetric_nativeTranslated hg a) Ψ) =
      nativeSecondVariableMetricNegativeTest hn S g hg
        (nativeProductTranslationTestCLM S a Ψ) := by
  unfold nativeSecondVariableMetricNegativeTest
  rw [nativeProductTranslationTestCLM_swap,
    native_product_translation_first_metric_test hn S g hg a,
    nativeProductTranslationTestCLM_swap]

end WeightedCalderon.DistributionRegularity
end
