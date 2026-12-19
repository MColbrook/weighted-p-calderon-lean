module
public import PhysicalKernelChartPairing

/-! One constructed smoothing symbol and one actual compact physical
Schwartz INPUT before every output test. The conclusion is the genuine
bounded physical H1/2 kernel form, not a separate Fourier model.
Codex AI; actual chart/surface/kernel realization and Bochner reading reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Sobolev ENNReal SchwartzMap Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable (D : SmoothBoundedDomain (n+1))
variable [B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1)))]

theorem exists_physical_schwartz_kernel_pairing
    (i : Fin B.N)
    (he : ContDiff ℝ ∞ (B.chart i)) (hs : ContDiff ℝ ∞ (B.chart i).symm)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (ρ0 σ : Space n → ℝ)
    (hρ0 : ContDiff ℝ ∞ ρ0) (hρ0c : HasCompactSupport ρ0)
    (hρ0V : tsupport ρ0⊆chartBoundaryParameterDomain
      (Ω := (D.carrier : Set (Space (n+1)))) i)
    (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ)
    (hσV : tsupport σ⊆chartBoundaryParameterDomain
      (Ω := (D.carrier : Set (Space (n+1)))) i) :
    ∃ (κ : Space (n+1) → ℝ) (a : Space n × Space n → ℂ),
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ tsupport κ⊆(B.chart i).source ∧
      OscillatoryKernel.IsSmoothingSymbol a ∧
      ∀ f : 𝓢(Space n,ℂ),∃ φ : 𝓓((⊤ : Opens (Space (n+1))),ℂ),
        φ.toFun=chartSchwartzPhysicalLift i κ σ f ∧
        tsupport φ.toFun⊆(B.chart i).source ∧
        (∀ y∈chartBoundaryParameterDomain
          (Ω := (D.carrier : Set (Space (n+1)))) i,
          φ (chartBoundaryParametrization i y)=(σ y:ℂ)*f y) ∧
        ∀ (ρ : Space n → ℝ),ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
          tsupport ρ⊆chartBoundaryParameterDomain
            (Ω := (D.carrier : Set (Space (n+1)))) i →
          (∀ y∈tsupport ρ,ρ0 y=1) →
          ∀ χ : 𝓓((⊤ : Opens (Space (n+1))),ℝ),
            tsupport χ.toFun⊆(B.chart i).source →
            (∀ y∈chartBoundaryParameterDomain
              (Ω := (D.carrier : Set (Space (n+1)))) i,
              χ (chartBoundaryParametrization i y)=ρ y) →
            Integrable (fun y : Space n =>
              ((ρ y*chartBoundaryJacobian i y:ℝ):ℂ)*
                OscillatoryKernel.quantization a f y) ∧
            ((physicalSmoothKernelBoundaryForm D K hK hKc
                (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
                (physicalFractionalTraceTwo D (compactBoundaryLift D
                  (physicalComplexTrialComponent φ Complex.reCLM))) : ℝ):ℂ)+
              Complex.I*(physicalSmoothKernelBoundaryForm D K hK hKc
                (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
                (physicalFractionalTraceTwo D (compactBoundaryLift D
                  (physicalComplexTrialComponent φ Complex.imCLM))) : ℝ)=
              ∫ y : Space n,((ρ y*chartBoundaryJacobian i y:ℝ):ℂ)*
                OscillatoryKernel.quantization a f y := by
  obtain ⟨κ,a,hκ,hκc,hκS,ha,_hFormula,hLift⟩ :=
    exists_physical_chart_smoothing_realization i he hs
      (fun q => (K q:ℂ)) (Complex.ofRealCLM.contDiff.comp hK)
      ρ0 σ hρ0 hρ0c hρ0V hσ hσc hσV
  refine ⟨κ,a,hκ,hκc,hκS,ha,?_⟩
  intro f
  have hBase := hLift f (0 : Space n)
  let φ : 𝓓((⊤ : Opens (Space (n+1))),ℂ) :=
    ⟨chartSchwartzPhysicalLift i κ σ f,hBase.1,hBase.2.1,subset_univ _⟩
  letI : IsFiniteMeasure (surfaceMeasure (D.carrier : Set (Space (n+1)))) :=
    ⟨surfaceMeasure_lt_top_of_isC1ExtensionAtlas⟩
  obtain ⟨S,hS,hRead⟩ := exists_smooth_complex_kernel_reading
    (surfaceMeasure (D.carrier : Set (Space (n+1)))) K hK hKc φ
  have hQuant (y : Space n) :
      (ρ0 y:ℂ)*S (chartBoundaryParametrization i y)=
        OscillatoryKernel.quantization a f y := by
    rw [(hRead (chartBoundaryParametrization i y)).2]
    exact (hLift f y).2.2.2.2.2
  refine ⟨φ,rfl,hBase.2.2.1,hBase.2.2.2.1,?_⟩
  intro ρ hρ hρc hρV hρone χ hχS hχ
  exact physical_smooth_kernel_chart_pairing D i K hK hKc φ S hS hRead
    a f ρ0 hρ0.continuous hQuant ρ hρ hρc hρV hρone χ hχS hχ

end WeightedCalderon.GreenSource
