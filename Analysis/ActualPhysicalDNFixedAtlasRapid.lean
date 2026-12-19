module
public import PhysicalChartWaveData
public import ActualPhysicalDNSmoothingOperator
public import ActualSingularDNSmoothingOperator

/-! Actual raw canonical physical DN differences are rapidly vanishing
on EVERY chosen genuine smooth finite atlas, including the SAME source
atlas used by the physical measured normal-face expansion. Actual source
inverse, common-collar kernel and Fourier integrations are constructed;
no equality between separately selected atlas witnesses is assumed.
Both exponent ranges retain true common SPD collar and fixed-field
closure continuity. No original boundary regularity or matched jets is
inferred. New Codex AI; actual source/trace/kernel
and attributed Fourier foundations are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource WeightedCalderon.SingularSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance fixedAtlasRapidDimPositive : Fact (0 < m+1) := ⟨by omega⟩
local instance fixedAtlasRapidDimNonzero : NeZero (m+1) := ⟨by omega⟩
local instance fixedAtlasRapidGradientExponent : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩

theorem exists_actual_superquadratic_DN_fixed_atlas_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hηne : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,a x≠0)
    (hηU : frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun ⊆ U) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α),
      ∀ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
      (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
      (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
      let Q := physicalBoundaryLocalizeForm D η
        (superquadraticPhysicalBoundaryForm D hp b.upper b.radius b.upper_nonneg b.radius_pos.le γ a
          b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp b.field_upper_ae-
          matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA)
      ∀ (i : Fin B.N) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
        tsupport ρ.toFun ⊆ (B.chart i).source →
        ∀ (d : Space m → ℂ) (hd : ContDiff ℝ ∞ d),HasCompactSupport d →
        tsupport d ⊆ SobolevSpace.Trace.C1.chartBoundaryParameterDomain (m := m)
          (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := B) i →
        ∀ (ξ : Space m),ξ≠0 → ∀ N : ℕ,∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
          |Q (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM)
              (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM)+
            Q (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM)
              (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM)| ≤ C*h^N := by
  dsimp only
  obtain ⟨α,hA,K,hK,hKc,hzero,hrep,hread⟩ :=
    exists_actual_physical_DN_difference_full_smoothing_realization D hp γ a hγ ha
      U hU G hG hGmatch η hηne hηU
  refine ⟨α,hA,?_⟩
  intro B he hs i ρ hsρ d hd hdc hds ξ hξ N
  obtain ⟨C,hC,hbound⟩ := physicalSmoothKernelBoundaryForm_chart_wave_rapid D B i (he i) (hs i) K hK hKc ρ hsρ d hd hdc hds ξ hξ N
  refine ⟨C,hC,fun h hh => ?_⟩
  simpa only [hrep] using hbound h hh

theorem exists_actual_singular_DN_fixed_atlas_wave_rapid
    (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hηne : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,a x≠0)
    (hηU : frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun ⊆ U) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    ∃ (δ : ℝ) (V : Set (Space (m+1))) (hδ : 0<δ),IsOpen V ∧ V⊆U ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖) ∧
      ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
        (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport χ.toFun ⊆ V ∧
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,χ.toFun x=1) ∧
        ∀ (B : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
          (he : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i) x))
          (hs : ∀ i,ContDiff ℝ ∞ (fun x => (B.chart i).symm x)),
          let Q := physicalBoundaryLocalizeForm D η
            (regularPhysicalBoundaryForm D hp hp2 b.upper δ b.upper_nonneg hδ γ a
              b.weight_measurable b.field_measurable b.weight_nonneg b.weight_upper
              χ.toFun χ.contDiff χ.hasCompactSupport-
              matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA)
          ∀ (i : Fin B.N) (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),
            tsupport ρ.toFun ⊆ (B.chart i).source →
            ∀ (d : Space m → ℂ) (hd : ContDiff ℝ ∞ d),HasCompactSupport d →
            tsupport d ⊆ SobolevSpace.Trace.C1.chartBoundaryParameterDomain (m := m)
              (Ω := (D.carrier : Set (Space (m+1)))) (hΩ := B) i →
            ∀ (ξ : Space m),ξ≠0 → ∀ N : ℕ,∃ C : ℝ,0<C ∧ ∀ h : ℝ,0<h →
              |Q (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM)
                  (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.reCLM)+
                Q (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM)
                  (physicalChartWaveDatum D B i (he i) ρ d hd ξ h Complex.imCLM)| ≤ C*h^N := by
  dsimp only
  obtain ⟨δ,V,hδ,hV,hVU,hband,α,hA,χ,hχV,hχone,K,hK,hKc,hzero,hrep,hread⟩ :=
    exists_actual_singular_DN_difference_full_smoothing_realization D hp hp2 γ a hγ ha
      U hU G hG hGmatch η hηne hηU
  refine ⟨δ,V,hδ,hV,hVU,hband,α,hA,χ,hχV,hχone,?_⟩
  intro B he hs i ρ hsρ d hd hdc hds ξ hξ N
  obtain ⟨C,hC,hbound⟩ := physicalSmoothKernelBoundaryForm_chart_wave_rapid D B i (he i) (hs i) K hK hKc ρ hsρ d hd hdc hds ξ hξ N
  refine ⟨C,hC,fun h hh => ?_⟩
  simpa only [hrep] using hbound h hh

end WeightedCalderon.GreenSource
