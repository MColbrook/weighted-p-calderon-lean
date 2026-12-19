module
public import PhysicalSmoothKernelForm
public import PhysicalRealImaginaryPair
public import PhysicalComplexTrialComponents

/-! Actual smooth complex reading of a genuine real compact smooth kernel.
Real Hilbert readings and true Bochner integrals are complexified explicitly;
this preserves the two real physical DN slots and their integrability.
Codex AI; attributed native compact-kernel L2 and Mathlib integral proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open scoped ContDiff Distributions ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem complex_integral_of_real_pair
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (r i : X → ℝ) (hr : Integrable r μ) (hi : Integrable i μ) :
    ((∫ x,r x ∂μ : ℝ):ℂ)+Complex.I*(∫ x,i x ∂μ : ℝ)=
      ∫ x,((r x:ℂ)+Complex.I*(i x:ℂ)) ∂μ := by
  have hrC : Integrable (fun x => (r x:ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hr
  have hiC : Integrable (fun x => (i x:ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hi
  rw [integral_add hrC (hiC.const_mul Complex.I),integral_const_mul]
  exact congrArg₂ (fun u v : ℂ => u+Complex.I*v)
    (Complex.ofRealCLM.integral_comp_comm hr).symm
    (Complex.ofRealCLM.integral_comp_comm hi).symm

theorem exists_smooth_complex_kernel_reading
    (μ : Measure (Space n)) [IsFiniteMeasure μ]
    (K : Space n × Space n → ℝ) (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K)
    (φ : 𝓓((⊤ : Opens (Space n)),ℂ)) :
    ∃ S : Space n → ℂ,ContDiff ℝ ∞ S ∧
      ∀ x : Space n,Integrable (fun y => (K (x,y):ℂ)*φ y) μ ∧
        S x=∫ y,(K (x,y):ℂ)*φ y ∂μ := by
  let r (y : Space n) := (φ y).re
  let i (y : Space n) := (φ y).im
  have hrs : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp φ.contDiff
  have his : ContDiff ℝ ∞ i := Complex.imCLM.contDiff.comp φ.contDiff
  have hrc : HasCompactSupport r :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport φ.toFun)
      φ.hasCompactSupport _ (fun y hy => by
        change (φ.toFun y).re=0
        rw [image_eq_zero_of_notMem_tsupport hy]; rfl)
  have hic : HasCompactSupport i :=
    BoundaryRapid.hasCompactSupport_of_zero_off_compact (tsupport φ.toFun)
      φ.hasCompactSupport _ (fun y hy => by
        change (φ.toFun y).im=0
        rw [image_eq_zero_of_notMem_tsupport hy]; rfl)
  have hrLp : MemLp r 2 μ := hrs.continuous.memLp_of_hasCompactSupport hrc
  have hiLp : MemLp i 2 μ := his.continuous.memLp_of_hasCompactSupport hic
  let Fr := hrLp.toLp r
  let Fi := hiLp.toLp i
  let Sr := smoothCompactKernelReading μ K hK hKc Fr
  let Si := smoothCompactKernelReading μ K hK hKc Fi
  have hSr := smoothCompactKernelReading_contDiff μ K hK hKc Fr
  have hSi := smoothCompactKernelReading_contDiff μ K hK hKc Fi
  have hR (x : Space n) : Integrable (fun y => K (x,y)*r y) μ ∧
      Sr x=∫ y,K (x,y)*r y ∂μ := by
    have h := smoothCompactKernelReading_integral μ K hK hKc Fr x
    have he : (fun y => K (x,y)*Fr y)=ᵐ[μ] fun y => K (x,y)*r y := by
      filter_upwards [hrLp.coeFn_toLp] with y hy
      rw [hy]
    exact ⟨h.1.congr he,h.2.trans (integral_congr_ae he)⟩
  have hI (x : Space n) : Integrable (fun y => K (x,y)*i y) μ ∧
      Si x=∫ y,K (x,y)*i y ∂μ := by
    have h := smoothCompactKernelReading_integral μ K hK hKc Fi x
    have he : (fun y => K (x,y)*Fi y)=ᵐ[μ] fun y => K (x,y)*i y := by
      filter_upwards [hiLp.coeFn_toLp] with y hy
      rw [hy]
    exact ⟨h.1.congr he,h.2.trans (integral_congr_ae he)⟩
  refine ⟨realImagPair Sr Si,
    contDiffOn_univ.mp (realImagPair_contDiffOn hSr.contDiffOn hSi.contDiffOn),?_⟩
  intro x
  have he : (fun y => ((K (x,y)*r y:ℝ):ℂ)+
      Complex.I*((K (x,y)*i y:ℝ):ℂ)) =
      (fun y => (K (x,y):ℂ)*φ y) := by
    funext y
    apply Complex.ext <;> simp [r,i] <;> ring
  refine ⟨?_,?_⟩
  · exact ((Complex.ofRealCLM.integrable_comp (hR x).1).add
      ((Complex.ofRealCLM.integrable_comp (hI x).1).const_mul Complex.I)).congr
        (Filter.EventuallyEq.of_eq he)
  · change (Sr x:ℂ)+Complex.I*(Si x:ℂ)=_
    rw [(hR x).2,(hI x).2,complex_integral_of_real_pair μ _ _ (hR x).1 (hI x).1]
    exact congrArg (fun F : Space n → ℂ => ∫ y,F y ∂μ) he

end WeightedCalderon.GreenSource
