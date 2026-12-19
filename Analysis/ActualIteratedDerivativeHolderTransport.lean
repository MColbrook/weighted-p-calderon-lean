module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Exact SAME-constant/exponent Holder transport between ACTUAL iterated
Frechet derivatives and actual derivatives of fderiv, by the genuine
curry-right LINEAR ISOMETRY. Zero-order actual jets are also isometric to
the scalar/vector values. No derivative reading, norm inequality or higher
regularity certificate is assumed. Codex AI;
Mathlib actual iterated derivative/currying identities reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_dist_iteratedFDeriv_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (x y : E) :
    dist (iteratedFDeriv ℝ k (fderiv ℝ f) x) (iteratedFDeriv ℝ k (fderiv ℝ f) y)=
      dist (iteratedFDeriv ℝ (k+1) f x) (iteratedFDeriv ℝ (k+1) f y) := by
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right]
  exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.dist_map _ _).symm

theorem actual_holderOn_iteratedFDeriv_fderiv_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (S : Set E) (C a : ℝ≥0) :
    HolderOnWith C a (iteratedFDeriv ℝ k (fderiv ℝ f)) S ↔
      HolderOnWith C a (iteratedFDeriv ℝ (k+1) f) S := by
  constructor
  · intro h
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hxy : dist (iteratedFDeriv ℝ (k+1) f x) (iteratedFDeriv ℝ (k+1) f y)≤
        (C : ℝ)*dist x y^(a : ℝ) := by
      rw [←actual_dist_iteratedFDeriv_fderiv k f x y]
      exact h.dist_le hx hy
    simpa only [dist_eq_norm] using hxy
  · intro h
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hxy : dist (iteratedFDeriv ℝ k (fderiv ℝ f) x)
        (iteratedFDeriv ℝ k (fderiv ℝ f) y)≤(C : ℝ)*dist x y^(a : ℝ) := by
      rw [actual_dist_iteratedFDeriv_fderiv k f x y]
      exact h.dist_le hx hy
    simpa only [dist_eq_norm] using hxy

theorem actual_holderOn_iteratedFDeriv_zero_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E) (C a : ℝ≥0) :
    HolderOnWith C a (iteratedFDeriv ℝ 0 f) S ↔ HolderOnWith C a f S := by
  have hDist (x y : E) : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y)=
      dist (f x) (f y) := by
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.dist_map]
  constructor
  · intro h
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hxy : dist (f x) (f y)≤(C : ℝ)*dist x y^(a : ℝ) := by
      rw [←hDist x y]
      exact h.dist_le hx hy
    simpa only [dist_eq_norm] using hxy
  · intro h
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hxy : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y)≤
        (C : ℝ)*dist x y^(a : ℝ) := by
      rw [hDist x y]
      exact h.dist_le hx hy
    simpa only [dist_eq_norm] using hxy

end WeightedCalderon.CriticalRegularity
