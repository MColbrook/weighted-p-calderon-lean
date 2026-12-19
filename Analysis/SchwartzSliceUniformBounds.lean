module
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Uniform frequency estimates for the partial Fourier transform of a genuine
joint Schwartz function. Actual parameter slices have seminorms bounded by the
same joint seminorm. Boundedness is transported by the genuine continuous
Fourier operator, giving one constant BEFORE every parameter and frequency.
Codex AI. Reuses attributed pinned Mathlib Schwartz
seminorm, multilinear chain rule and locally-convex boundedness theorems. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SchwartzSlices
open Set MeasureTheory Bornology
open scoped SchwartzMap FourierTransform ContDiff
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem partial_iteratedFDeriv_norm_le (f : P × E → F)
    (hf : ContDiff ℝ ∞ f) (x : P) (y : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z : E => f (x,z)) y‖ ≤
      ‖iteratedFDeriv ℝ n f (x,y)‖ := by
  let L : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  let g : P × E → F := fun z => f ((x,0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have hid : (fun z : E => f (x,z)) = g ∘ L := by
    funext z
    simp [g,L]
  rw [hid,L.iteratedFDeriv_comp_right hg y (by simp)]
  calc
    ‖(iteratedFDeriv ℝ n g (L y)).compContinuousLinearMap (fun _ => L)‖ ≤
        ‖iteratedFDeriv ℝ n g (L y)‖ * ∏ i : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n g (L y)‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ P E)
    _ = ‖iteratedFDeriv ℝ n f (x,y)‖ := by
      rw [mul_one]
      simp only [g,iteratedFDeriv_comp_add_left]
      simp [L]

def slice (f : 𝓢(P × E,F)) (x : P) : 𝓢(E,F) where
  toFun y := f (x,y)
  smooth' := f.smooth'.comp (contDiff_const.prodMk contDiff_id)
  decay' k n := by
    obtain ⟨C,_,hC⟩ := f.decay k n
    refine ⟨C,fun y => ?_⟩
    have hy : ‖y‖ ≤ ‖(x,y)‖ := le_max_right _ _
    have hd := partial_iteratedFDeriv_norm_le f f.smooth' x y n
    calc
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : E => f (x,z)) y‖ ≤
          ‖(x,y)‖ ^ k * ‖iteratedFDeriv ℝ n f (x,y)‖ := by gcongr
      _ ≤ C := hC (x,y)

@[simp] theorem slice_apply (f : 𝓢(P × E,F)) (x : P) (y : E) :
    slice f x y = f (x,y) := rfl

theorem slice_seminorm_le (f : 𝓢(P × E,F)) (x : P) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (slice f x) ≤ SchwartzMap.seminorm ℝ k n f := by
  apply SchwartzMap.seminorm_le_bound
  · exact apply_nonneg _ _
  · intro y
    have hy : ‖y‖ ≤ ‖(x,y)‖ := le_max_right _ _
    have hd := partial_iteratedFDeriv_norm_le f f.smooth' x y n
    calc
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (slice f x) y‖ ≤
          ‖(x,y)‖ ^ k * ‖iteratedFDeriv ℝ n f (x,y)‖ := by
        change ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : E => f (x,z)) y‖ ≤ _
        gcongr
      _ ≤ _ := SchwartzMap.le_seminorm ℝ k n f (x,y)

theorem slices_isVonNBounded (f : 𝓢(P × E,F)) :
    IsVonNBounded ℝ (range (slice f)) := by
  apply (schwartz_withSeminorms ℝ E F).isVonNBounded_iff_seminorm_bddAbove.mpr
  intro i
  refine ⟨SchwartzMap.seminorm ℝ i.1 i.2 f,?_⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact slice_seminorm_le f x i.1 i.2

end WeightedCalderon.SchwartzSlices

namespace WeightedCalderon.SchwartzSlices
open Set MeasureTheory Bornology
open scoped SchwartzMap FourierTransform ContDiff
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem fourier_slices_uniform_decay (f : 𝓢(P × E,F)) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : P) (ξ : E),
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (𝓕 (slice f x) : 𝓢(E,F)) ξ‖ ≤ C := by
  have hB := (slices_isVonNBounded f).image (SchwartzMap.fourierTransformCLM ℝ)
  obtain ⟨C,hC,hBound⟩ :=
    (schwartz_withSeminorms ℝ E F).isVonNBounded_iff_seminorm_bounded.mp hB (k,n)
  refine ⟨C,hC,fun x ξ => ?_⟩
  exact (SchwartzMap.le_seminorm ℝ k n (𝓕 (slice f x)) ξ).trans
    (hBound _ ⟨slice f x,⟨x,rfl⟩,rfl⟩).le

end WeightedCalderon.SchwartzSlices
