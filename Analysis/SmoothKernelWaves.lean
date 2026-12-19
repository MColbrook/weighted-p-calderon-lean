module

public import CompactDoubleKernel

/-!
# Actual smooth kernels on compact boundary waves have rapidly decaying pairings

The kernel may be globally noncompact. Actual compact support of the wave
amplitude makes its joint kernel compact; smoothness, integrability and the
phase identity are proved. The result is a literal double kernel pairing,
not an assumed decay field. Its equality with any particular physical DN
form difference and existence of that smoothing kernel remain separate.
Author: Codex AI. Reuses Mathlib complex calculus,
compact-support and Fourier/Fubini proofs with their existing attribution.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option backward.isDefEq.respectTransparency false

def localizedComplexKernel (κ : E × E → ℂ) (a : E → ℂ) (q : E × E) : ℂ :=
  κ q * a q.2 * star (a q.1)

def complexBoundaryWave (a : E → ℂ) (ξ : E) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((⟪x,ξ⟫_ℝ / h : ℝ) : ℂ) * Complex.I) * a x

def complexKernelQuadratic (κ : E × E → ℂ) (f : E → ℂ) : ℂ :=
  ∫ x, ∫ y, κ (x,y) * f y * star (f x)

theorem localizedComplexKernel_smooth (κ : E × E → ℂ) (hκ : ContDiff ℝ ∞ κ)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (localizedComplexKernel κ a) := by
  have hstar : ContDiff ℝ ∞ (fun q : E × E ↦ star (a q.1)) :=
    (RCLike.conjCLE.contDiff).comp (ha.comp contDiff_fst)
  exact (hκ.mul (ha.comp contDiff_snd)).mul hstar

theorem localizedComplexKernel_compact (κ : E × E → ℂ) (a : E → ℂ) (ha : HasCompactSupport a) :
    HasCompactSupport (localizedComplexKernel κ a) := by
  apply (ha.prod ha).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (ha.isClosed.prod ha.isClosed)
  intro q hq
  constructor
  · by_contra hx
    apply hq
    simp only [localizedComplexKernel, image_eq_zero_of_notMem_tsupport hx, star_zero, mul_zero]
  · by_contra hy
    apply hq
    simp only [localizedComplexKernel, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]

theorem complexKernelQuadratic_wave_eq_pairedKernelIntegral
    (κ : E × E → ℂ) (a : E → ℂ) (ξ : E) (h : ℝ) :
    complexKernelQuadratic κ (complexBoundaryWave a ξ h) =
      pairedKernelIntegral (localizedComplexKernel κ a) ξ h := by
  have hphase (x y : E) :
      Complex.exp (((⟪y,ξ⟫_ℝ / h : ℝ) : ℂ) * Complex.I) *
        star (Complex.exp (((⟪x,ξ⟫_ℝ / h : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-((⟪x,ξ⟫_ℝ - ⟪y,ξ⟫_ℝ) / h) : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold complexKernelQuadratic pairedKernelIntegral
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change κ (x,y) * (Complex.exp _ * a y) * star (Complex.exp _ * a x) = _
  rw [star_mul]
  calc
    _ = (Complex.exp (((⟪y,ξ⟫_ℝ / h : ℝ) : ℂ) * Complex.I) *
        star (Complex.exp (((⟪x,ξ⟫_ℝ / h : ℝ) : ℂ) * Complex.I))) *
          localizedComplexKernel κ a (x,y) := by unfold localizedComplexKernel; ring
    _ = _ := by rw [hphase]; rfl

theorem smooth_kernel_compact_wave_quadratic_rapid (κ : E × E → ℂ) (hκ : ContDiff ℝ ∞ κ)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ‖complexKernelQuadratic κ (complexBoundaryWave a ξ h)‖ ≤ C * h ^ N := by
  obtain ⟨C,hC,hbound⟩ := smooth_compact_double_oscillatory_rapid (localizedComplexKernel κ a)
    (localizedComplexKernel_smooth κ hκ a ha) (localizedComplexKernel_compact κ a hc) ξ hξ N
  refine ⟨C,hC,fun h hh ↦ ?_⟩
  rw [complexKernelQuadratic_wave_eq_pairedKernelIntegral]
  exact hbound h hh

end WeightedCalderon.BoundaryRapid
