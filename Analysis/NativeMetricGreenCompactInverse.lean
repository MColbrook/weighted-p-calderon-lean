module

public import NativeProductTestSwap
public import NativeMetricGreenPotential

/-! True compact-Laplace inverse action for a distribution-defined symmetric
metric Green kernel. Genuine native test symmetry and the actual FIRST-variable
product law derive the exact projected function distribution. Actual local
reading uniqueness then gives pointwise equality with the SAME original compact
test, with correct metric density/sign and no Green/inverse certificate.
Codex AI; actual native swap/projection, root metric
tensor identity and Mathlib function-distribution uniqueness reused/attributed. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_metric_green_compact_inverse
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K Ψ = K (nativeProductTestSwap S S Ψ)) (ψ : 𝓓(S,ℝ)) :
    nativeTensorProjection S S K (nativeMetricNegativeTestCLM hn S g hg ψ) =
      Distribution.ofFun S (fun x => chartVolume g x*ψ x)
        (volume.restrict (S : Set E)) ⊤ := by
  have hLI : LocallyIntegrableOn (fun x => chartVolume g x*ψ x) (S : Set E)
      (volume.restrict (S : Set E)) :=
    ((contDiffOn_metric_volume hg).mul ψ.contDiff.contDiffOn).continuousOn.locallyIntegrableOn
      S.isOpen.measurableSet
  ext φ
  rw [nativeTensorProjection_apply,
    hSym (nativeTensorTest S S φ (nativeMetricNegativeTestCLM hn S g hg ψ)),
    nativeProductTestSwap_tensor,
    ← nativeFirstVariableMetricNegativeTestCLM_tensor,hK,
    Distribution.ofFun_apply hLI]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (ψ x*φ x)*chartVolume g x = φ x • (chartVolume g x*ψ x)
    simp only [smul_eq_mul]
    ring)

theorem native_metric_green_compact_inverse_reading
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K Ψ = K (nativeProductTestSwap S S Ψ)) (ψ : 𝓓(S,ℝ))
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u (S : Set E))
    (hread : ∀ q ∈ (S : Set E), ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      (nativeTensorProjection S S K (nativeMetricNegativeTestCLM hn S g hg ψ)).comp
          (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
        Distribution.ofFun O (fun x => chartVolume g x*u x)
          (volume.restrict (O : Set E)) ⊤) :
    EqOn u ψ (S : Set E) := by
  have hinv := native_metric_green_compact_inverse hn S g hg K hK hSym ψ
  intro x hx
  obtain ⟨O,hxO,hOS,hrep⟩ := hread x hx
  have hinv' : (nativeTensorProjection S S K
        (nativeMetricNegativeTestCLM hn S g hg ψ)).comp
        (TestFunction.monoCLM ℝ : 𝓓(S,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun S (fun y => chartVolume g y*ψ y)
        (volume.restrict (S : Set E)) ⊤ := by
    ext φ
    have he : (TestFunction.monoCLM ℝ φ : 𝓓(S,ℝ)) = φ := by
      ext y
      simp only [TestFunction.monoCLM_apply,le_refl,and_self,ite_true]
    rw [ContinuousLinearMap.comp_apply,he,hinv]
  have heq := native_distribution_density_readings_agree S O S hOS le_rfl
    (chartVolume g) (contDiffOn_metric_volume hg) (metricDensity_nonzero S g hg)
    (nativeTensorProjection S S K (nativeMetricNegativeTestCLM hn S g hg ψ))
    u ψ (hu.mono hOS) ψ.contDiff.contDiffOn hrep hinv'
  exact heq ⟨hxO,hx⟩

end WeightedCalderon.DistributionRegularity
end
