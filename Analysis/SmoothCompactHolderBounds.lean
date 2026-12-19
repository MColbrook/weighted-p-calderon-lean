module
public import BoundedHolderOperations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic
/-! Actual global Holder and norm constants for smooth compact cutoffs.
Pinned Mathlib's proved compact-C1 global Lipschitz theorem constructs the
Lipschitz constants; actual compact bounds and the attributed bounded-Lipschitz
Holder proof supply every displayed constant. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem exists_global_holder_bound_of_smooth_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (a : ℝ≥0) (ha : a≤1) :
    ∃ C M : ℝ≥0,HolderWith C a f ∧ ∀ x,‖f x‖≤(M : ℝ) := by
  obtain ⟨M,hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  let Mn : ℝ≥0 := NNReal.mk (max M 0) (le_max_right _ _)
  have hMn (x : E) : ‖f x‖≤(Mn : ℝ) := by
    change ‖f x‖≤max M 0
    exact (hM x).trans (le_max_left _ _)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  exact ⟨L+2*Mn,Mn,holderWith_of_bounded_lipschitz f L Mn a ha hL hMn,hMn⟩

theorem exists_smooth_compact_scalar_cutoff_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (a : ℝ≥0) (ha : a≤1) :
    ∃ Cχ Cχd Mχ Mχd : ℝ≥0,
      HolderWith Cχ a χ ∧ HolderWith Cχd a (fderiv ℝ χ) ∧
      (∀ x,‖χ x‖≤(Mχ : ℝ)) ∧ (∀ x,‖fderiv ℝ χ x‖≤(Mχd : ℝ)) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  have hDer : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  obtain ⟨Cχ,Mχ,hCχ,hMχ⟩ := exists_global_holder_bound_of_smooth_compact χ hχ hχc a ha
  obtain ⟨Cχd,Mχd,hCχd,hMχd⟩ := exists_global_holder_bound_of_smooth_compact
    (fderiv ℝ χ) hDer (hχc.fderiv ℝ) a ha
  exact ⟨Cχ,Cχd,Mχ,Mχd,hCχ,hCχd,hMχ,hMχd⟩

end WeightedCalderon.CriticalRegularity
