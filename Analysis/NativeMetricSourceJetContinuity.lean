module

public import ProjectedPotentialJetMapNested
public import MetricProjectionNormalizationRestriction
public import LocalPositiveMatrixNative
public import MatrixHarmonicCutoffGeometry
public import OpenBallLocalization

/-! GENUINE compact-source to classical-word continuity for an arbitrary native metric Green distribution. All bounded balls, actual smooth symmetric native elliptic coefficients, annular geometry, normalized source PDE, H1/smooth residuals, source/jet estimates and continuity are DERIVED. No L1 column, reference Green, inverse/regularity/jet-bound/continuity certificate is supplied. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN CalderonN.Elliptic
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_native_metric_green_source_classical_word_CLM
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (H : Compacts E) (hHS : (H : Set E) ⊆ (S : Set E))
    (b : List (Fin n)) (q : E) (hq : q ∈ (S : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      ∃ J : 𝓓_{H}(E,ℝ) →L[ℝ] ℝ,
        (∀ f : 𝓓_{H}(E,ℝ), ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (O : Set E) ∧
          (densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
            (metricDensity_nonzero S g hg) (nativeTensorProjection S S T
              (TestFunction.ofSupportedIn hHS f))).comp
              (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
              Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ ∧
          J f = PDE.iteratedPartialDeriv b u q) ∧
        (∀ (f : 𝓓_{H}(E,ℝ)) (u : E → ℝ), ContDiffOn ℝ ∞ u (O : Set E) →
          (densityNormalizeDistribution hn S (chartVolume g) (contDiffOn_metric_volume hg)
            (metricDensity_nonzero S g hg) (nativeTensorProjection S S T
              (TestFunction.ofSupportedIn hHS f))).comp
              (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
              Distribution.ofFun O u (volume.restrict (O : Set E)) ⊤ →
          J f = PDE.iteratedPartialDeriv b u q) := by
  obtain ⟨R,Ω,hR,_hball,hqΩ,hΩb,hΩc,hΩclS⟩ :=
    exists_bounded_open_ball_localization S q hq
  have hΩS : Ω ≤ S := subset_closure.trans hΩclS
  obtain ⟨a,ha,hs,hag,hpos,α,A,hA,hArep⟩ := exists_local_positive_matrix_native_data S Ω hΩc hΩclS
    (fun i j x => divergenceCoeff g x i j) (contDiffOn_divergenceCoeff hg)
    (fun i j x hx => divergenceCoeff_symm hg hx i j)
    (fun x hx => divergenceMatrix_posDef g x (hg.2 x hx))
  obtain ⟨O,hqO,hOΩ,K,hOK,V,hV,hVc,hVΩ,U,hU,hUc,hUV,hKU,L,hLU,
      χ,hχ,hχc,hχV,W,hW,hOW,hχW,hAnnulus⟩ :=
    exists_matrix_harmonic_cutoff_geometry Ω q hqΩ
  let ρ := chartVolume g
  have hρ : ContDiffOn ℝ ∞ ρ (S : Set E) := contDiffOn_metric_volume hg
  have hρne : ∀ x ∈ (S : Set E), ρ x ≠ 0 := metricDensity_nonzero S g hg
  let w := fun x => (ρ x)⁻¹
  have hw : ContDiffOn ℝ ∞ w (Ω : Set E) := (hρ.inv hρne).mono hΩS
  have hforce (f : 𝓓_{H}(E,ℝ)) (φ : 𝓓(Ω,ℝ)) :
      restrictedMultipliedTensorProjection hn S S Ω T w hw (TestFunction.ofSupportedIn hHS f)
        (matrixTestOperator a ha Ω φ) =
        ∫ x, (f x*ρ x)*φ x ∂volume.restrict (Ω : Set E) :=
    native_metric_green_projected_matrix_forcing hn S Ω hΩS g hg T hT a ha
      (fun x hx => hag x (subset_closure hx)) (TestFunction.ofSupportedIn hHS f) φ
  obtain ⟨J,hall,hany⟩ := exists_projectedPotential_classical_word_CLM_nested
    Ω O hOΩ hn hΩb A hA a ha hs hArep K hOK V hV hVc hVΩ
    U hU hUc hUV hKU (fun x hx => hpos x ((subset_closure.trans hVΩ) ((subset_closure.trans hUV) hx)))
    L hLU χ hχ hχc hχV W hW hOW hχW hAnnulus (fun x hx => hpos x (hOΩ hx))
    S S hΩS T H hHS ρ hρ w hw b q hqO hforce
  have he (f : 𝓓_{H}(E,ℝ)) := normalized_tensor_projection_nested_restriction
    hn S S Ω O hOΩ hΩS T ρ hρ hρne (TestFunction.ofSupportedIn hHS f)
  refine ⟨O,hqO,hOΩ.trans hΩS,J,?_,?_⟩
  · intro f
    obtain ⟨u,hu,hr,hJ⟩ := hall f
    exact ⟨u,hu,(he f).trans hr,hJ⟩
  · intro f u hu hr
    exact hany f u hu ((he f).symm.trans hr)

end WeightedCalderon.DistributionRegularity
end
