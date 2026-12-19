module

public import ApproximationCoefficients
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform global bounds from genuine compact slow support

This derives the uniform derivative and Lipschitz bounds for the corrected
slow coordinate map from the actual finite coefficient families. It reuses
Mathlib's kernel-checked mean value inequality (S. Gouezel and Y. Kudryashov,
Mathlib.Analysis.Calculus.MeanValue, Apache-2.0).
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

section General

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def HasUniformCompactSlowSupport (F : E × ℝ → G) : Prop :=
  ∃ S : Set E, IsCompact S ∧ ∀ x ∉ S, ∀ h : ℝ, F (x, h) = 0

theorem exists_uniform_partialFirst_norm_bound (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (hFc : HasUniformCompactSlowSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ h : ℝ, |h| ≤ 1 → ‖Parametric.partialFirst F (x, h)‖ ≤ C := by
  obtain ⟨S, hS, hzero⟩ := hFc
  have hD : Continuous (Parametric.partialFirst F) := (Parametric.partialFirst_contDiff F hF).continuous
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x h hh
  by_cases hx : x ∈ S
  · exact (hC (x, h) ⟨hx, abs_le.mp hh⟩).trans (le_max_right _ _)
  · have heq : (fun y : E => F (y, h)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hzero y hy h
    have hDz : fderiv ℝ (fun y : E => F (y, h)) x = 0 := by
      simpa using heq.fderiv_eq (𝕜 := ℝ)
    rw [← (Parametric.partialFirst_hasFDerivAt F hF x h).fderiv, hDz, norm_zero]
    exact le_max_left _ _

theorem exists_uniform_lipschitz_slices (F : E × ℝ → G) (hF : ContDiff ℝ ∞ F)
    (hFc : HasUniformCompactSlowSupport F) :
    ∃ C : NNReal, ∀ h : ℝ, |h| ≤ 1 → LipschitzWith C (fun x => F (x, h)) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_partialFirst_norm_bound F hF hFc
  refine ⟨⟨C, hC⟩, fun h hh => ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun x => (Parametric.partialFirst_hasFDerivAt F hF x h).differentiableAt)
  intro x
  rw [(Parametric.partialFirst_hasFDerivAt F hF x h).fderiv]
  exact hbound x h hh

theorem exists_uniform_norm_bound (F : E × ℝ → G) (hF : Continuous F)
    (hFc : HasUniformCompactSlowSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ h : ℝ, |h| ≤ 1 → ‖F (x, h)‖ ≤ C := by
  obtain ⟨S, hS, hzero⟩ := hFc
  obtain ⟨C, hC⟩ := (hS.prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x h hh
  by_cases hx : x ∈ S
  · exact (hC (x, h) ⟨hx, abs_le.mp hh⟩).trans (le_max_right _ _)
  · rw [hzero x hx h, norm_zero]
    exact le_max_left _ _

end General

variable {ι : Type} [Fintype ι]

theorem finiteAmplitudeFamily_compact_slow_support (f : ℕ → EuclideanSpace ℝ ι → ℝ)
    (hf : ∀ j, HasCompactSupport (f j)) (M : ℕ) :
    HasUniformCompactSlowSupport (finiteAmplitudeFamily f M) := by
  induction M with
  | zero =>
    refine ⟨∅, isCompact_empty, ?_⟩
    intro x hx h
    simp [finiteAmplitudeFamily]
  | succ M ih =>
    obtain ⟨S, hS, hzero⟩ := ih
    refine ⟨S ∪ tsupport (f M), hS.union (hf M), ?_⟩
    intro x hx h
    have hxS : x ∉ S := fun hy => hx (Or.inl hy)
    have hxf : x ∉ tsupport (f M) := fun hy => hx (Or.inr hy)
    have hsum : (∑ j ∈ Finset.range M, h ^ j * f j x) = 0 := hzero x hxS h
    simp only [finiteAmplitudeFamily, Finset.sum_range_succ]
    rw [hsum, image_eq_zero_of_notMem_tsupport hxf]
    ring

def slowCorrectionFamily (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι :=
  ell z • EuclideanSpace.basisFun ι ℝ a + theta z • EuclideanSpace.basisFun ι ℝ b

theorem slowCorrectionFamily_contDiff (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) :
    ContDiff ℝ ∞ (slowCorrectionFamily a b ell theta) := by
  have he : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ =>
      ell z • EuclideanSpace.basisFun ι ℝ a) := hell.smul contDiff_const
  have ht : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ =>
      theta z • EuclideanSpace.basisFun ι ℝ b) := htheta.smul contDiff_const
  convert! he.add ht using 1

theorem slowCorrectionFamily_compact_slow_support (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : HasUniformCompactSlowSupport ell) (htheta : HasUniformCompactSlowSupport theta) :
    HasUniformCompactSlowSupport (slowCorrectionFamily a b ell theta) := by
  obtain ⟨S, hS, hezero⟩ := hell
  obtain ⟨T, hT, htzero⟩ := htheta
  refine ⟨S ∪ T, hS.union hT, ?_⟩
  intro x hx h
  have hxS : x ∉ S := fun hy => hx (Or.inl hy)
  have hxT : x ∉ T := fun hy => hx (Or.inr hy)
  simp only [slowCorrectionFamily, hezero x hxS h, htzero x hxT h, zero_smul, add_zero]

end

end WeightedCalderon.Profile
