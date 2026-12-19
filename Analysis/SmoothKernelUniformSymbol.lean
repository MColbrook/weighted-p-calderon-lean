module
public import SmoothKernelOscillatorySymbol
public import SchwartzSliceUniformBounds

/-! Actual uniform frequency estimates of the oscillatory symbol of ANY smooth
compact kernel. The joint displacement kernel is constructed as a Schwartz
function, and its genuine partial Fourier transform supplies one bound before
ALL physical positions and frequencies. No uniform-bound certificate is an
input. Mixed physical derivatives are a further theorem.
Codex AI; attributed pinned Mathlib Schwartz/Fourier/
locally-convex proofs are reused through the imported auxiliary modules. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem jointDisplacement_hasCompactSupport {K : E × E → ℂ}
    (hKc : HasCompactSupport K) :
    HasCompactSupport (fun q : E × E => K (q.1,q.1-q.2)) := by
  have hc : IsCompact ((fun q : E × E => (q.1,q.1-q.2)) '' tsupport K) :=
    hKc.image (continuous_fst.prodMk (continuous_fst.sub continuous_snd))
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ hc.isClosed
  rintro ⟨x,y⟩ hxy
  refine ⟨(x,x-y),subset_tsupport K hxy,?_⟩
  ext <;> simp

def jointDisplacementSchwartz (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) : 𝓢(E × E,ℂ) :=
  (jointDisplacement_hasCompactSupport hKc).toSchwartzMap
    (hKs.comp (contDiff_fst.prodMk (contDiff_fst.sub contDiff_snd)))

theorem oscillatorySymbol_eq_fourier_joint_slice (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) (x : E) :
    oscillatorySymbol K hKc hKs x =
      𝓕 (SchwartzSlices.slice (jointDisplacementSchwartz K hKc hKs) x) := by rfl

theorem exists_oscillatorySymbol_uniform_frequency_decay (K : E × E → ℂ)
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ∞ K) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : E),
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (oscillatorySymbol K hKc hKs x) ξ‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ :=
    SchwartzSlices.fourier_slices_uniform_decay (jointDisplacementSchwartz K hKc hKs) k n
  refine ⟨C,hC,fun x ξ => ?_⟩
  rw [oscillatorySymbol_eq_fourier_joint_slice]
  exact hB x ξ

end WeightedCalderon.OscillatoryKernel
