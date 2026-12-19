module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Actual full iterated derivatives under translations and contractive
affine pullbacks. This keeps state directions unscaled in the later
semiclassical product map. Codex AI; Mathlib derivative composition
and multilinear operator norm proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem actual_iteratedFDeriv_translation_invariant
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X→Y) (a : X) (hPeriod : ∀ x,f (a+x)=f x)
    (k : ℕ) (x : X) :
    iteratedFDeriv ℝ k f (a+x)=iteratedFDeriv ℝ k f x := by
  have hEq : (fun y => f (a+y))=f := funext hPeriod
  rw [←iteratedFDeriv_comp_add_left k a x,hEq]

theorem actual_norm_iteratedFDeriv_affine_comp_le
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Y→Z) (hf : ContDiff ℝ ∞ f)
    (L : X→L[ℝ]Y) (hL : ‖L‖≤1) (a : Y) (k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (fun v => f (a+L v)) x‖≤
      ‖iteratedFDeriv ℝ k f (a+L x)‖ := by
  have hShift : ContDiff ℝ ∞ (fun v => f (a+v)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ k ((fun v => f (a+v)) ∘ L) x‖≤_
  rw [L.iteratedFDeriv_comp_right hShift x (by simp),
    iteratedFDeriv_comp_add_left]
  have hp : (∏ i : Fin k,‖L‖)≤1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => hL)
  exact ((iteratedFDeriv ℝ k f (a+L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin k => L)).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hp (norm_nonneg (iteratedFDeriv ℝ k f (a+L x))))

end WeightedCalderon
end
