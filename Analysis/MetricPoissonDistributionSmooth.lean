module

public import MetricHarmonicDistributionSmooth
public import LocalPoissonDistributionSmooth

/-! True metric Poisson local regularity with exact source/density/sign.
Normalize the native metric-volume distribution by reciprocal rho, so the
Euclidean divergence forcing is rho*F. The ACTUAL local Poisson theorem derives
one smooth reading and original PDE; exact density recovery returns the SAME
original native distribution. No inverse/H1/regularity certificate is supplied.
AI-author Codex AI; root's proved inhomogeneous elliptic
construction and actual native metric-density calculus are reused/attributed. -/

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

theorem metric_poisson_distribution_smooth_near
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F (S : Set E)) (T : 𝓓'(S,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), T (nativeMetricNegativeTestCLM hn S g hg φ) =
      ∫ x, (chartVolume g x*F x)*φ x ∂volume.restrict (S : Set E))
    (q : E) (hq : q ∈ (S : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
        (∀ x ∈ (O : Set E), -laplace g f x = F x) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O (fun x => chartVolume g x*f x)
            (volume.restrict (O : Set E)) ⊤ := by
  let ρ := chartVolume g
  have hρ : ContDiffOn ℝ ∞ ρ (S : Set E) := contDiffOn_metric_volume hg
  have hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0 := metricDensity_nonzero S g hg
  let TN := densityNormalizeDistribution hn S ρ hρ hρne T
  have heq : ∀ φ : 𝓓(S,ℝ),
      TN (localMatrixTestOperator S (fun i j x => divergenceCoeff g x i j)
        (contDiffOn_divergenceCoeff hg)
        (fun i j x hx => divergenceCoeff_symm hg hx i j) φ) =
        ∫ x, (ρ x*F x)*φ x ∂volume.restrict (S : Set E) := by
    intro φ
    rw [densityNormalized_metric_negative_action]
    exact hT φ
  obtain ⟨O,hqO,hOS,f,hf,hpf,hrep⟩ :=
    elliptic_poisson_distribution_smooth_near S hn
      (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg)
      (fun i j x hx => divergenceCoeff_symm hg hx i j)
      (fun x hx => divergenceMatrix_posDef g x (hg.2 x hx))
      (fun x => ρ x*F x) (hρ.mul hF) TN heq q hq
  refine ⟨O,hqO,hOS,f,hf,?_,?_⟩
  · intro x hx
    have hgo : SmoothMetric (O : Set E) g :=
      ⟨fun i j => (hg.1 i j).mono hOS,fun y hy => hg.2 y (hOS hy)⟩
    have hd := chartVolume_mul_laplace_eq_divergence O.isOpen hgo hf hx
    change ρ x*laplace g f x =
      Lop (fun i j y => divergenceCoeff g y i j) f x at hd
    have he : ρ x*(-laplace g f x) = ρ x*F x := by
      calc
        _ = -Lop (fun i j y => divergenceCoeff g y i j) f x := by rw [← hd]; ring
        _ = ρ x*F x := hpf x hx
    exact mul_left_cancel₀ (hρne x (hOS hx)) he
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
