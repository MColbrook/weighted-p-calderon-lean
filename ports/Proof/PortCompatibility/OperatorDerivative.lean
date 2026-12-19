module

public import Mathlib

/-! Concrete operator postcomposition derivative bounds used to avoid
re-elaborating deep Sobolev instance towers in the selective port.
Developed with Codex AI. The chain rule and operator norm
proofs reuse Mathlib, Apache-2.0. No new analytic hypothesis is introduced. -/

@[expose] public section

noncomputable section

namespace CalderonPortCompatibility

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem fderiv_postcomp_eq (L : X →L[ℝ] Y) (f : P → X) {p : P} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun t ↦ L (f t)) p = L.comp (fderiv ℝ f p) :=
  (L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv

theorem norm_fderiv_postcomp_le (L : X →L[ℝ] Y) (f : P → X) {p : P}
    (hf : DifferentiableAt ℝ f p) :
    ‖fderiv ℝ (fun t ↦ L (f t)) p‖ ≤ ‖L‖ * ‖fderiv ℝ f p‖ := by
  rw [fderiv_postcomp_eq L f hf]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end CalderonPortCompatibility
