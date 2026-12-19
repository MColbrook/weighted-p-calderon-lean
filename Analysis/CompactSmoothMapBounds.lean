module

public import CompactPhysicalProjectedDatum
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Fixed smooth maps have genuinely constructed compact realizations and
global map/derivative Lipschitz and derivative norm bounds. These bounds precede
every later PDE state and radius. Reuses Mathlib's proved compact-C1 Lipschitz
theorem and compact continuous norm bounds, and the actual cutoff constructor.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric TopologicalSpace
open scoped NNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_smooth_compact_map_derivative_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ (L Ld B : ℝ≥0), 1 ≤ L ∧ 1 ≤ Ld ∧ 1 ≤ B ∧
      LipschitzWith L f ∧ LipschitzWith Ld (fderiv ℝ f) ∧
      ∀ x, ‖fderiv ℝ f x‖ ≤ (B : ℝ) := by
  letI : NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hdfc : HasCompactSupport (fderiv ℝ f) := hfc.fderiv (𝕜 := ℝ)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  obtain ⟨Ld,hLd⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hdfc hdf (by simp)
  obtain ⟨M,hM⟩ := hdfc.exists_bound_of_continuous hdf.continuous
  let B : ℝ≥0 := ⟨max M 1,by positivity⟩
  refine ⟨max L 1,max Ld 1,B,le_max_right _ _,le_max_right _ _,?_,?_,?_,?_⟩
  · exact_mod_cast le_max_right M 1
  · exact hL.weaken (le_max_left _ _)
  · exact hLd.weaken (le_max_left _ _)
  · intro x
    exact (hM x).trans (le_max_left _ _)

theorem exists_actual_compact_smooth_map_near_compact
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : EuclideanSpace ℝ (Fin n) → F) (hS : ContDiff ℝ ∞ S)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → F)
      (V : Set (EuclideanSpace ℝ (Fin n))) (L Ld B : ℝ≥0),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ IsOpen V ∧ K ⊆ V ∧
      (∀ x ∈ V, f =ᶠ[nhds x] S) ∧ 1 ≤ L ∧ 1 ≤ Ld ∧ 1 ≤ B ∧
      LipschitzWith L f ∧ LipschitzWith Ld (fderiv ℝ f) ∧
      ∀ x, ‖fderiv ℝ f x‖ ≤ (B : ℝ) := by
  obtain ⟨ζ,V,hV,hKV,hζ⟩ := exists_actual_test_function_one_near_compact K hK
  let f := fun y => ζ y • S y
  have hf : ContDiff ℝ ∞ f := ζ.contDiff.smul hS
  have hfc : HasCompactSupport f := ζ.hasCompactSupport.smul_right
  obtain ⟨L,Ld,B,hL,hLd,hB,hLf,hLdf,hBound⟩ :=
    exists_actual_smooth_compact_map_derivative_bounds f hf hfc
  refine ⟨f,V,L,Ld,B,hf,hfc,hV,hKV,?_,hL,hLd,hB,hLf,hLdf,hBound⟩
  intro x hx
  filter_upwards [hζ x hx] with y hy
  dsimp only [f]
  rw [show ζ y = 1 from hy,one_smul]

end WeightedCalderon.CriticalRegularity
