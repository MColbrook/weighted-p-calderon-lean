module

public import NativeDistributionReadingUniqueness
public import MetricHarmonicDistributionSmooth

/-! A true smooth metric-density function distribution harmonic in the genuine
native test sense is classically harmonic for the ORIGINAL metric.
Actual local elliptic distribution regularity, true ofFun restriction/injectivity
and positive density give pointwise identification. No weak-to-classical
certificate is supplied. Codex AI; independently reviewed native
metric regularity and actual reading uniqueness reused with attribution. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_smooth_metric_harmonic_of_action_zero
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (w : E → ℝ)
    (hw : ContDiffOn ℝ ∞ w (S : Set E))
    (hact : ∀ φ : 𝓓(S,ℝ),
      Distribution.ofFun S (fun x => chartVolume g x*w x)
        (volume.restrict (S : Set E)) ⊤
        (nativeMetricNegativeTestCLM hn S g hg φ) = 0) :
    ∀ x ∈ (S : Set E), laplace g w x = 0 := by
  let T := Distribution.ofFun S (fun x => chartVolume g x*w x)
    (volume.restrict (S : Set E)) ⊤
  have hρ := contDiffOn_metric_volume hg
  have hLI : LocallyIntegrableOn (fun x => chartVolume g x*w x)
      (S : Set E) (volume.restrict (S : Set E)) :=
    (hρ.mul hw).continuousOn.locallyIntegrableOn S.isOpen.measurableSet
  intro x hx
  obtain ⟨O,hxO,hOS,f,hf,hPf,hrep⟩ :=
    metric_harmonic_distribution_smooth_near hn S g hg T hact x hx
  have hbase : T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun O (fun y => chartVolume g y*w y)
        (volume.restrict (O : Set E)) ⊤ :=
    native_ofFun_restrict O S hOS _ hLI
  have he := native_smooth_function_distribution_injective O
    (fun y => chartVolume g y*w y) (fun y => chartVolume g y*f y)
    ((hρ.mul hw).mono hOS) ((hρ.mono hOS).mul hf) (hbase.symm.trans hrep)
  have heq : EqOn w f (O : Set E) := by
    intro y hy
    exact mul_left_cancel₀ (metricDensity_nonzero S g hg y (hOS hy)) (he hy)
  have hLap := laplace_congrOn (g := g) (h := g) O.isOpen
    (fun _ _ => rfl) heq hxO
  exact hLap.trans (hPf x hxO)

end WeightedCalderon.DistributionRegularity
end
