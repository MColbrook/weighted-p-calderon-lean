module
public import PhysicalComplexKernelPairing
public import PhysicalChartSmoothingRealization

/-! Exact chart quantization of the SAME physical smooth-kernel pairing.
The true surface Jacobian remains in the output integral; the INPUT
Jacobian is already part of the constructed coordinate symbol.
The output plateau is used only on the actual test support. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Sobolev ENNReal SchwartzMap Distributions
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
variable (D : SmoothBoundedDomain (n+1))
variable [B : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1)))]

theorem physical_smooth_kernel_chart_pairing
    (i : Fin B.N)
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (φ : 𝓓((⊤ : Opens (Space (n+1))),ℂ))
    (S : Space (n+1) → ℂ) (hS : ContDiff ℝ ∞ S)
    (hRead : ∀ x,Integrable (fun y => (K (x,y):ℂ)*φ y)
        (surfaceMeasure (D.carrier : Set (Space (n+1)))) ∧
      S x=∫ y,(K (x,y):ℂ)*φ y
        ∂surfaceMeasure (D.carrier : Set (Space (n+1))))
    (a : Space n × Space n → ℂ) (f : 𝓢(Space n,ℂ))
    (ρ0 : Space n → ℝ) (hρ0 : Continuous ρ0)
    (hQuant : ∀ y,(ρ0 y:ℂ)*S (chartBoundaryParametrization i y)=
      OscillatoryKernel.quantization a f y)
    (ρ : Space n → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρV : tsupport ρ⊆chartBoundaryParameterDomain
      (Ω := (D.carrier : Set (Space (n+1)))) i)
    (hρone : ∀ y∈tsupport ρ,ρ0 y=1)
    (χ : 𝓓((⊤ : Opens (Space (n+1))),ℝ))
    (hχS : tsupport χ.toFun⊆(B.chart i).source)
    (hχ : ∀ y∈chartBoundaryParameterDomain
      (Ω := (D.carrier : Set (Space (n+1)))) i,
      χ (chartBoundaryParametrization i y)=ρ y) :
    Integrable (fun y : Space n =>
      ((ρ y*chartBoundaryJacobian i y:ℝ):ℂ)*
        OscillatoryKernel.quantization a f y) ∧
    ((physicalSmoothKernelBoundaryForm D K hK hKc
        (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
        (physicalFractionalTraceTwo D
          (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM))) : ℝ):ℂ)+
      Complex.I*(physicalSmoothKernelBoundaryForm D K hK hKc
        (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
        (physicalFractionalTraceTwo D
          (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM))) : ℝ)=
      ∫ y : Space n,((ρ y*chartBoundaryJacobian i y:ℝ):ℂ)*
        OscillatoryKernel.quantization a f y := by
  let V := chartBoundaryParameterDomain (Ω := (D.carrier : Set (Space (n+1)))) i
  let H (x : Space (n+1)) := (χ x:ℂ)*S x
  let q (y : Space n) := ((ρ y*chartBoundaryJacobian i y:ℝ):ℂ)*
    OscillatoryKernel.quantization a f y
  have hQa : Continuous (OscillatoryKernel.quantization a f) := by
    have he : OscillatoryKernel.quantization a f =
        fun y => (ρ0 y:ℂ)*S (chartBoundaryParametrization i y) :=
      funext (fun y => (hQuant y).symm)
    rw [he]
    exact (Complex.ofRealCLM.continuous.comp hρ0).mul
      (hS.continuous.comp (contDiff_chartBoundaryParametrization i).continuous)
  have hqc : Continuous q :=
    (Complex.ofRealCLM.continuous.comp
      (hρ.continuous.mul (continuous_chartBoundaryJacobian i))).mul hQa
  have hqSupport : HasCompactSupport q :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport ρ) hρc _
      (fun y hy => by
        dsimp only [q]
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,Complex.ofReal_zero,zero_mul])
  have hqI : Integrable q := hqc.integrable_of_hasCompactSupport hqSupport
  have hHs : HasCompactSupport H :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact
      (tsupport χ.toFun) χ.hasCompactSupport _
      (fun x hx => by
        change (χ.toFun x:ℂ)*S x=0
        rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_mul])
  have hHχ : tsupport H⊆tsupport χ.toFun :=
    closure_minimal (fun x hx => by
      by_contra h
      apply hx
      change (χ.toFun x:ℂ)*S x=0
      rw [image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,zero_mul])
      (isClosed_tsupport _)
  have hHS : tsupport H⊆(B.chart i).source := hHχ.trans hχS
  have hArea := physical_chart_surface_integral_of_compact_support i H
    ((Complex.ofRealCLM.continuous.comp χ.continuous).mul hS.continuous) hHs hHS
  refine ⟨hqI,(physical_smooth_kernel_complex_pairing D K hK hKc φ S hS hRead χ).2.trans ?_⟩
  rw [hArea.2.2]
  calc
    _ = ∫ y in V,q y := by
      apply setIntegral_congr_fun (isOpen_chartBoundaryParameterDomain i).measurableSet
      intro y hy
      change chartBoundaryJacobian i y • ((χ (chartBoundaryParametrization i y):ℂ)*
        S (chartBoundaryParametrization i y))=q y
      rw [hχ y hy]
      by_cases hz : ρ y=0
      · simp [q,hz]
      · have hOne := hρone y (subset_tsupport ρ hz)
        have hQ := hQuant y
        rw [hOne,Complex.ofReal_one,one_mul] at hQ
        dsimp only [q]
        rw [←hQ,RCLike.real_smul_eq_coe_mul,Complex.ofReal_mul]
        ac_rfl
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      dsimp only [q]
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hρV ht)),
        zero_mul,Complex.ofReal_zero,zero_mul])

end WeightedCalderon.GreenSource
