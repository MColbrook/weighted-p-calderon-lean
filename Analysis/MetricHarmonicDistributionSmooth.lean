module

public import MetricNativeDistributionOperators
public import RealPartDistribution

/-! True LOCAL smoothness for native distributions harmonic for the literal
metric negative-Laplacian. The Euclidean matrix normalization divides ONLY the
test by rho=sqrt(det g); recovery multiplies the actual smooth reading by rho.
Every matrix smoothness/symmetry/SPD and operator identity is derived from the
actual metric. No reference Green, L1 column, H1 or regularity certificate.
AI-author Codex AI; actual density/test/H1/hypoellipticity and
pinned CalderonN metric divergence calculus are reused with attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open CalderonN CalderonN.Elliptic
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem metric_harmonic_distribution_smooth_near
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (T : 𝓓'(S,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), T (nativeMetricNegativeTestCLM hn S g hg φ) = 0)
    (q : E) (hq : q ∈ (S : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
        (∀ x ∈ (O : Set E), laplace g f x = 0) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O (fun x => chartVolume g x*f x)
            (volume.restrict (O : Set E)) ⊤ := by
  let ρ := chartVolume g
  have hρ : ContDiffOn ℝ ∞ ρ (S : Set E) := contDiffOn_metric_volume hg
  have hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0 := metricDensity_nonzero S g hg
  let TN := densityNormalizeDistribution hn S ρ hρ hρne T
  obtain ⟨O,hqO,hOS,f,hf,hpf,hrep⟩ :=
    elliptic_harmonic_distribution_smooth_near S hn
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg)
      (fun i j x hx => divergenceCoeff_symm hg hx i j)
      (fun x hx => divergenceMatrix_posDef g x (hg.2 x hx)) TN
      (densityNormalized_metric_harmonic hn S g hg T hT) q hq
  refine ⟨O,hqO,hOS,f,hf,?_,?_⟩
  · intro x hx
    have hgo : SmoothMetric (O : Set E) g :=
      ⟨fun i j => (hg.1 i j).mono hOS,fun y hy => hg.2 y (hOS hy)⟩
    have hd := chartVolume_mul_laplace_eq_divergence O.isOpen hgo hf hx
    change chartVolume g x*laplace g f x =
      Lop (fun i j y => divergenceCoeff g y i j) f x at hd
    rw [hpf x hx] at hd
    exact (mul_eq_zero.mp hd).resolve_left (hρne x (hOS hx))
  · have hr := densityNormalizeDistribution_restrict hn O S hOS ρ hρ hρne T
    have hlocal : densityNormalizeDistribution hn O ρ (hρ.mono hOS)
        (fun x hx => hρne x (hOS hx))
        (T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ))) =
        Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ :=
      hr.symm.trans hrep
    exact densityNormalizeDistribution_reading hn O ρ (hρ.mono hOS)
      (fun x hx => hρne x (hOS hx)) _ f hf hlocal

end WeightedCalderon.DistributionRegularity
end
