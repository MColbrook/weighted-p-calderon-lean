module

public import MetricPoissonDistributionSmooth
public import NativeDistributionReadingUniqueness
public import CompatibleSmoothGluing
public import Proof.CalderonN.GreenWeak

/-! ONE globally coherent smooth reading for an actual metric Poisson
 distribution, with original classical forcing and genuine SAME-T local readings.
Compatibility is DERIVED from native restriction/ofFun injectivity/full support.
Actual pointwise gluing and operator locality preserve the classical equation.
No global T=ofFun equality is inferred merely from this local reading statement.
Codex AI; attributed local Poisson construction,
Mathlib native uniqueness and actual PDEAtlas compatible gluing are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem metric_poisson_distribution_smooth_global
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F (S : Set E)) (T : 𝓓'(S,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), T (nativeMetricNegativeTestCLM hn S g hg φ) =
      ∫ x, (chartVolume g x*F x)*φ x ∂volume.restrict (S : Set E)) :
    ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (S : Set E) ∧
      (∀ x ∈ (S : Set E), -laplace g u x = F x) ∧
      ∀ q ∈ (S : Set E), ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O (fun x => chartVolume g x*u x)
            (volume.restrict (O : Set E)) ⊤ := by
  classical
  have hlocal := fun q : (S : Set E) =>
    metric_poisson_distribution_smooth_near hn S g hg F hF T hT q q.2
  choose O hqO hOS f hf hp hrep using hlocal
  have hcover : (S : Set E) ⊆ ⋃ q : (S : Set E), (O q : Set E) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hqO ⟨x,hx⟩⟩
  have hcompat : ∀ q r : (S : Set E),
      EqOn (f q) (f r) ((O q : Set E) ∩ (O r : Set E)) := by
    intro q r
    exact native_distribution_density_readings_agree S (O q) (O r)
      (hOS q) (hOS r) (chartVolume g) (contDiffOn_metric_volume hg)
      (metricDensity_nonzero S g hg) T (f q) (f r) (hf q) (hf r) (hrep q) (hrep r)
  obtain ⟨u,hu,heq⟩ := GreenSource.exists_smooth_gluing_of_compatible_local_family
    (S : Set E) (fun q : (S : Set E) => (O q : Set E))
    (fun q => (O q).isOpen) hOS hcover f hf hcompat
  refine ⟨u,hu,?_,?_⟩
  · intro x hx
    let q : (S : Set E) := ⟨x,hx⟩
    have he := laplace_congrOn (g := g) (h := g) (O q).isOpen (fun _ _ => rfl) (heq q) (hqO q)
    exact (congrArg (fun z : ℝ => -z) he).trans (hp q x (hqO q))
  · intro q hq
    let r : (S : Set E) := ⟨q,hq⟩
    refine ⟨O r,hqO r,hOS r,(hrep r).trans ?_⟩
    apply Distribution.ofFun_congr_ae (Ω := O r)
      (μ := volume.restrict (O r : Set E)) (n := ⊤)
    apply (ae_restrict_iff' (O r).isOpen.measurableSet).mpr
    exact Filter.Eventually.of_forall (fun x hx =>
      congrArg (fun z : ℝ => chartVolume g x*z) ((heq r hx).symm))

end WeightedCalderon.DistributionRegularity
end
