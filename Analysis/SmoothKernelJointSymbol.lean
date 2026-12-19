module
public import SmoothKernelOscillatorySymbol
public import CompactParametricSmoothIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The actual oscillatory kernel symbol is jointly smooth in (x,xi).
A change of variables writes its integral over ONE fixed compact set in the
original source variable. Smooth differentiation is proved by the actual
compact-parameter integral theorem, rather than postulated. Uniform mixed
rapid-decay estimates and boundary-chart application remain separate.
Codex AI; pinned Mathlib Fourier/Haar/calculus proofs
are reused with the attribution in the imported auxiliary modules. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set MeasureTheory
open WeightedCalderon.CompactParameterIntegral
open scoped ContDiff SchwartzMap FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem oscillatorySymbol_original_variable (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) (x ξ : E) :
    oscillatorySymbol K hKc hKs x ξ =
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) *
        ∫ z : E, Complex.exp (((2 * Real.pi * inner ℝ z ξ : ℝ) : ℂ) * Complex.I) *
          K (x,z) := by
  rw [oscillatorySymbol_integral]
  calc
    _ = ∫ z : E, Complex.exp (((-2 * Real.pi * inner ℝ (x-z) ξ : ℝ) : ℂ) * Complex.I) *
        K (x,z) := by
      simpa using (MeasureTheory.integral_sub_left_eq_self
        (fun y : E => Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
          K (x,x-y)) volume x).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have heq : (((-2 * Real.pi * inner ℝ (x-z) ξ : ℝ) : ℂ) * Complex.I) =
          (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * inner ℝ z ξ : ℝ) : ℂ) * Complex.I) := by
        rw [inner_sub_left]
        push_cast
        ring
      rw [heq, Complex.exp_add, mul_assoc]

theorem oscillatorySymbol_compact_integral (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) (x ξ : E) :
    oscillatorySymbol K hKc hKs x ξ =
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) *
        ∫ z in Prod.snd '' tsupport K,
          Complex.exp (((2 * Real.pi * inner ℝ z ξ : ℝ) : ℂ) * Complex.I) * K (x,z) := by
  rw [oscillatorySymbol_original_variable]
  congr 1
  rw [← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
  intro z hz
  have hzero : K (x,z) = 0 := by
    by_contra hn
    exact hz.2 ⟨(x,z), subset_tsupport K hn, rfl⟩
  simp [hzero]

theorem oscillatorySymbol_joint_smooth (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun q : E × E => oscillatorySymbol K hKc hKs q.1 q.2) := by
  let f : (E × E) → E → ℂ := fun q z =>
    Complex.exp (((2 * Real.pi * inner ℝ z q.2 : ℝ) : ℂ) * Complex.I) * K (q.1,z)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    have hphase : ContDiff ℝ ∞ (fun q : (E × E) × E =>
        Complex.exp (Complex.ofRealCLM (2 * Real.pi * inner ℝ q.2 q.1.2) * Complex.I)) := by
      have hr : ContDiff ℝ ∞ (fun q : (E × E) × E =>
          2 * Real.pi * inner ℝ q.2 q.1.2) :=
        contDiff_const.mul (contDiff_snd.inner ℝ contDiff_fst.snd)
      exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp
    exact hphase.mul (hKs.comp (contDiff_fst.fst.prodMk contDiff_snd))
  have hi := contDiff_compact_parametric_integral f hf
    (Prod.snd '' tsupport K) (hKc.image continuous_snd)
  have hp : ContDiff ℝ ∞ (fun q : E × E =>
      Complex.exp (Complex.ofRealCLM (-2 * Real.pi * inner ℝ q.1 q.2) * Complex.I)) := by
    have hr : ContDiff ℝ ∞ (fun q : E × E =>
        -2 * Real.pi * inner ℝ q.1 q.2) :=
      contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd)
    exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp
  convert hp.mul hi using 1
  ext q
  exact oscillatorySymbol_compact_integral K hKc hKs q.1 q.2

end WeightedCalderon.OscillatoryKernel
