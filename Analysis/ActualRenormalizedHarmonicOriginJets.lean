module
public import Proof.CalderonN.DilationHarmonic
/-! Matching actual value and first derivative give both zero origin jets
of the SAME affine-subtracted lambda^-2 normalization. No jet or Taylor
conclusion is assumed. Codex AI; original Calderon normalization
and Mathlib ordinary chain/product calculus are reused. -/
@[expose] public noncomputable section
namespace CalderonN
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_renormalizedHarmonic_origin_jets
    {dim : ℕ} {Ω : Set (X dim)} (hΩ : IsOpen Ω) (h0 : (0:X dim)∈Ω)
    {u : X dim→ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (c : ℝ) (L : X dim→L[ℝ]ℝ) (hc : u 0=c)
    (hL : fderiv ℝ u 0=L) (lam : ℝ) :
    renormalizedHarmonic c L u lam 0=0 ∧
      fderiv ℝ (renormalizedHarmonic c L u lam) 0=0 := by
  refine ⟨by simp [renormalizedHarmonic,hc],?_⟩
  let Lin : X dim→L[ℝ]X dim := lam • ContinuousLinearMap.id ℝ (X dim)
  have hdu : HasFDerivAt u L (Lin 0) := by
    simpa only [Lin,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      smul_zero,hL] using
      ((hu.contDiffAt (hΩ.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hComp : HasFDerivAt (fun y : X dim => u (lam • y)) (L.comp Lin) 0 := by
    simpa only [Function.comp_def,Lin,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply] using hdu.comp 0 Lin.hasFDerivAt
  have hAffine : HasFDerivAt (fun y : X dim => c+lam*L y) (lam • L) 0 := by
    simpa only [ContinuousLinearMap.smul_apply,smul_eq_mul] using
      ((lam • L).hasFDerivAt (x := 0)).const_add c
  have hZero : L.comp Lin-lam • L=0 := by
    ext y
    simp [Lin]
  have hScaled := (hComp.sub hAffine).const_smul ((lam^2)⁻¹)
  rw [hZero,smul_zero] at hScaled
  simpa only [renormalizedHarmonic,smul_eq_mul] using! hScaled.fderiv

end CalderonN
end
