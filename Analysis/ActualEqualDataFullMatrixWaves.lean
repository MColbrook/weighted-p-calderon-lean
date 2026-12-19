module
public import ActualEqualDataMatrixWaves
public import PhysicalFullBoundaryCutoff

/-! A source-only full-boundary comparison of the actual SPD DN wave
energies from equal original p>2 physical DATA. Compactness constructs
a real smooth cutoff equal to one on the entire physical frontier; its
true H1/2 multiplier is the identity, so both localizations disappear
on EVERY datum. All source kernels and rapid estimates remain derived.
Actual full regular-boundary/common-collar and closure-continuity inputs
are explicit. No smoothing, wave, trace or matched-jet certificate is
supplied. New Codex AI; prior attributions retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource
open SobolevSpace.Trace.C1
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_equal_superquadratic_data_full_matrix_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ₁ γ₂ : Space (m+1) → ℝ) (a₁ a₂ : Space (m+1) → Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hData : actualSuperquadraticDataForm D hp γ₁ a₁ hγ₁ ha₁=
      actualSuperquadraticDataForm D hp γ₂ a₂ hγ₂ ha₂)
    (U₁ U₂ : Set (Space (m+1))) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (G₁ G₂ : CalderonN.MetricField (m+1))
    (hG₁ : CalderonN.SmoothMetric univ G₁) (hG₂ : CalderonN.SmoothMetric univ G₂)
    (hMatch₁ : EqOn G₁ (fun x i j => LinearizedLocal.coefficient p γ₁ a₁ i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U₁))
    (hMatch₂ : EqOn G₂ (fun x i j => LinearizedLocal.coefficient p γ₂ a₂ i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U₂))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (hBoundary₁ : frontier (D.carrier : Set (Space (m+1)))⊆U₁)
    (hBoundary₂ : frontier (D.carrier : Set (Space (m+1)))⊆U₂) :
    ∃ (α₁ : ℝ) (hEll₁ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G₁ hG₁ 1)) α₁)
      (α₂ : ℝ) (hEll₂ : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G₂ hG₂ 1)) α₂),
      ∀ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
        (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
        (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
        let P₁ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G₁ hG₁ 1)) hEll₁
        let P₂ := matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G₂ hG₂ 1)) hEll₂
        ∀ (i : Fin B.N) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
          tsupport ρ.toFun⊆(B.chart i).source →
          ∀ (d : Space m → ℂ) (hd : ContDiff ℝ ∞ d),HasCompactSupport d →
          tsupport d⊆@chartBoundaryParameterDomain m (D.carrier : Set (Space (m+1))) B i →
          ∀ (ξ : Space m),ξ≠0 → ∀ N : ℕ,∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
            let r := physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM
            let s := physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM
            |(P₁ r r+P₁ s s)-(P₂ r r+P₂ s s)|≤C*h^N := by
  obtain ⟨η,hηU,hηone,hηId⟩ := exists_physical_full_boundary_cutoff D (U₁∩U₂) (hU₁.inter hU₂)
    (fun x hx => ⟨hBoundary₁ hx,hBoundary₂ hx⟩)
  obtain ⟨α₁,hEll₁,α₂,hEll₂,hRapid⟩ := exists_actual_equal_superquadratic_data_matrix_wave_rapid
    D hp γ₁ γ₂ a₁ a₂ hγ₁ hγ₂ ha₁ ha₂ hData U₁ U₂ hU₁ hU₂ G₁ G₂ hG₁ hG₂ hMatch₁ hMatch₂
    η (fun x hx => hne₁ x hx.1) (fun x hx => hne₂ x hx.1)
    (fun x hx => hBoundary₁ hx.1) (fun x hx => hBoundary₂ hx.1)
  refine ⟨α₁,hEll₁,α₂,hEll₂,?_⟩
  intro B he hs
  dsimp only
  intro i ρ hρ d hd hdc hds ξ hξ N
  obtain ⟨C,hC,hB⟩ := hRapid B he hs i ρ hρ d hd hdc hds ξ hξ N
  refine ⟨C,hC,?_⟩
  intro h hh
  simpa only [physicalBoundaryLocalizeForm_apply,hηId,ContinuousLinearMap.id_apply] using hB h hh

end WeightedCalderon.GreenSource
