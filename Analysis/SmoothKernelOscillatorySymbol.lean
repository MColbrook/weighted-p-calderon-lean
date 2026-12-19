module
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Group.Integral

/-! A genuine oscillatory Fourier symbol for a smooth compact kernel.
For each physical point, the displacement slice is constructed as a Schwartz
function; its Fourier transform has all frequency derivatives rapidly decaying.
The kernel operator is exactly reconstructed by a Fourier integral on Schwartz
inputs. This is not yet a uniform mixed physical/frequency symbol theorem or
an application to the paper's boundary charts.

Attribution: the Schwartz decay/Fourier/inversion and convolution proofs are
reused from pinned Mathlib, especially SchwartzSpace.Basic (Mathlib authors),
SchwartzSpace.Fourier (Sebastien Gouezel and Moritz Doll), and Fourier.Convolution
(Moritz Doll), under Apache 2.0. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open MeasureTheory Set
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem displacementSlice_hasCompactSupport {K : E × E → ℂ}
    (hKc : HasCompactSupport K) (x : E) :
    HasCompactSupport (fun y : E => K (x, x - y)) := by
  have hC : IsCompact (Prod.snd '' tsupport K) := hKc.image continuous_snd
  have hCx : IsCompact ((fun z : E => x - z) '' (Prod.snd '' tsupport K)) :=
    hC.image (continuous_const.sub continuous_id)
  apply hCx.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ hCx.isClosed
  intro y hy
  exact ⟨x-y, ⟨(x,x-y), subset_tsupport K hy, rfl⟩, by abel⟩

def displacementSlice (K : E × E → ℂ) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x : E) : 𝓢(E, ℂ) :=
  (displacementSlice_hasCompactSupport hKc x).toSchwartzMap
    (hKs.comp (contDiff_const.prodMk (contDiff_const.sub contDiff_id)))

@[simp] theorem displacementSlice_apply (K : E × E → ℂ) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x y : E) :
    displacementSlice K hKc hKs x y = K (x, x-y) := rfl

def oscillatorySymbol (K : E × E → ℂ) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x : E) : 𝓢(E, ℂ) :=
  𝓕 (displacementSlice K hKc hKs x)

theorem oscillatorySymbol_integral (K : E × E → ℂ) (hKc : HasCompactSupport K)
    (hKs : ContDiff ℝ ∞ K) (x ξ : E) :
    oscillatorySymbol K hKc hKs x ξ =
      ∫ y : E, Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) *
        K (x,x-y) := by
  change 𝓕 (displacementSlice K hKc hKs x) ξ = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  rfl

theorem oscillatorySymbol_frequency_decay (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) (x : E) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : E,
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (oscillatorySymbol K hKc hKs x) ξ‖ ≤ C :=
  (oscillatorySymbol K hKc hKs x).decay k n

theorem kernel_operator_fourier_reconstruction (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K)
    (u : 𝓢(E, ℂ)) (x : E) :
    (∫ z : E, K (x,z) * u z) =
      ∫ ξ : E, Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        (oscillatorySymbol K hKc hKs x ξ * 𝓕 u ξ) := by
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let k : 𝓢(E, ℂ) := displacementSlice K hKc hKs x
  calc
    (∫ z : E, K (x,z) * u z) =
        ∫ y : E, K (x,x-y) * u (x-y) := by
      exact (MeasureTheory.integral_sub_left_eq_self
        (fun z : E => K (x,z) * u z) volume x).symm
    _ = SchwartzMap.convolution B k u x := by
      rw [SchwartzMap.convolution_apply]
      rfl
    _ = 𝓕⁻ (SchwartzMap.pairing B (𝓕 k) (𝓕 u)) x := rfl
    _ = _ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      rfl

end WeightedCalderon.OscillatoryKernel
