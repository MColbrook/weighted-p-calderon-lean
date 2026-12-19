module
public import ComplexKernelSmoothReading

/-! Literal complexification of the genuine physical smooth-kernel form.
The first slot is the OUTPUT test, the second the INPUT; no unproved
kernel symmetry or slot exchange is used. All outer integrability is derived.
Codex AI; actual native trace/kernel and Bochner integral facts reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Sobolev ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem physical_smooth_kernel_complex_pairing
    (D : SmoothBoundedDomain (n+1))
    (K : Space (n+1) × Space (n+1) → ℝ)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (φ : 𝓓((⊤ : Opens (Space (n+1))),ℂ))
    (S : Space (n+1) → ℂ) (hS : ContDiff ℝ ∞ S)
    (hRead : ∀ x,Integrable (fun y => (K (x,y):ℂ)*φ y)
        (surfaceMeasure (D.carrier : Set (Space (n+1)))) ∧
      S x=∫ y,(K (x,y):ℂ)*φ y
        ∂surfaceMeasure (D.carrier : Set (Space (n+1))))
    (χ : 𝓓((⊤ : Opens (Space (n+1))),ℝ)) :
    Integrable (fun x => (χ x:ℂ)*S x)
      (surfaceMeasure (D.carrier : Set (Space (n+1)))) ∧
    ((physicalSmoothKernelBoundaryForm D K hK hKc
        (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
        (physicalFractionalTraceTwo D
          (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.reCLM))) : ℝ):ℂ)+
      Complex.I*(physicalSmoothKernelBoundaryForm D K hK hKc
        (physicalFractionalTraceTwo D (compactBoundaryLift D χ))
        (physicalFractionalTraceTwo D
          (compactBoundaryLift D (physicalComplexTrialComponent φ Complex.imCLM))) : ℝ)=
      ∫ x,(χ x:ℂ)*S x ∂surfaceMeasure (D.carrier : Set (Space (n+1))) := by
  letI : Boundary.C1ExtensionAtlas (n+1) (D.carrier : Set (Space (n+1))) :=
    D.geometricAtlas
  letI : IsFiniteMeasure (surfaceMeasure (D.carrier : Set (Space (n+1)))) :=
    ⟨Trace.C1.surfaceMeasure_lt_top_of_isC1ExtensionAtlas⟩
  let μ := surfaceMeasure (D.carrier : Set (Space (n+1)))
  let H (x : Space (n+1)) := (χ x:ℂ)*S x
  have hHc : Continuous H :=
    ((Complex.ofRealCLM.continuous.comp χ.continuous).mul hS.continuous)
  have hHsupport : HasCompactSupport H :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact
      (tsupport χ.toFun) χ.hasCompactSupport _
      (fun x hx => by
        change (χ.toFun x:ℂ)*S x=0
        rw [image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_mul])
  have hHI : Integrable H μ := hHc.integrable_of_hasCompactSupport hHsupport
  let R (x : Space (n+1)) := χ x*(S x).re
  let I (x : Space (n+1)) := χ x*(S x).im
  have hR : Integrable R μ :=
    (Complex.reCLM.integrable_comp hHI).congr (by
      filter_upwards with x
      simp [Function.comp_def,H,R])
  have hI : Integrable I μ :=
    (Complex.imCLM.integrable_comp hHI).congr (by
      filter_upwards with x
      simp [Function.comp_def,H,I])
  have hReal (x : Space (n+1)) :
      (S x).re=∫ y,(φ y).re*K (x,y) ∂μ := by
    calc
      _ = (∫ y,(K (x,y):ℂ)*φ y ∂μ).re := congrArg Complex.re (hRead x).2
      _ = _ := (Complex.reCLM.integral_comp_comm (hRead x).1).symm.trans (by
        apply integral_congr_ae
        filter_upwards with y
        simp [mul_comm])
  have hImag (x : Space (n+1)) :
      (S x).im=∫ y,(φ y).im*K (x,y) ∂μ := by
    calc
      _ = (∫ y,(K (x,y):ℂ)*φ y ∂μ).im := congrArg Complex.im (hRead x).2
      _ = _ := (Complex.imCLM.integral_comp_comm (hRead x).1).symm.trans (by
        apply integral_congr_ae
        filter_upwards with y
        simp [mul_comm])
  have hFormR := physicalSmoothKernelBoundaryForm_on_tests
    D K hK hKc χ (physicalComplexTrialComponent φ Complex.reCLM)
  have hFormI := physicalSmoothKernelBoundaryForm_on_tests
    D K hK hKc χ (physicalComplexTrialComponent φ Complex.imCLM)
  refine ⟨hHI,?_⟩
  rw [hFormR,hFormI]
  change ((∫ x,χ x*(∫ y,(φ y).re*K (x,y) ∂μ) ∂μ : ℝ):ℂ)+
    Complex.I*(∫ x,χ x*(∫ y,(φ y).im*K (x,y) ∂μ) ∂μ : ℝ)=_
  simp_rw [←hReal,←hImag]
  rw [complex_integral_of_real_pair μ R I hR hI]
  apply integral_congr_ae
  filter_upwards with x
  apply Complex.ext <;> simp [R,I,H]

end WeightedCalderon.GreenSource
