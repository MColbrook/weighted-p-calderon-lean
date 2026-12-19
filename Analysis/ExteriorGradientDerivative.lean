module
public import ExteriorGradientGate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! True derivative and sign calculus of the smooth exterior test map.
All derivatives are actual Mathlib Frechet derivatives of the constructed
smooth transition, not matrix fields supplied as certificates. The scalar
transition is nondecreasing. These constitutive identities alone assert no
PDE energy bound or unknown regularity. Reuse Mathlib chain/product,
monotone derivative and smooth-transition proofs, Apache-2.0; new assembly
Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open scoped NNReal ContDiff RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem nativeExteriorGate_nonneg {n : ℕ} (A : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : 0 ≤ nativeExteriorGate A q :=
  Real.smoothTransition.nonneg _

 theorem nativeExteriorGate_le_one {n : ℕ} (A : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : nativeExteriorGate A q ≤ 1 :=
  Real.smoothTransition.le_one _

 theorem smoothTransition_deriv_nonneg (t : ℝ) :
    0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

 theorem hasFDerivAt_nativeExteriorGate {n : ℕ} (A : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (nativeExteriorGate A)
      ((2*deriv Real.smoothTransition (‖q‖^2-A)) • innerSL ℝ q) q := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have ht := (hsm.differentiable (by simp) (‖q‖^2-A)).hasDerivAt
  have hn := (hasStrictFDerivAt_norm_sq q).hasFDerivAt.sub_const A
  convert! ht.comp_hasFDerivAt q hn using 1
  ext v
  simp only [smul_apply,innerSL_apply_apply,smul_eq_mul]
  ring

 theorem nativeExteriorGate_fderiv_apply {n : ℕ} (A : ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (nativeExteriorGate A) q v=
      (2*deriv Real.smoothTransition (‖q‖^2-A)) * ⟪q, v⟫_ℝ := by
  rw [(hasFDerivAt_nativeExteriorGate A q).fderiv]
  rfl

 theorem nativeExteriorFlux_fderiv_apply {n : ℕ} (A : ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ 1 J) (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (nativeExteriorFlux A J) q v=
      ((2*deriv Real.smoothTransition (‖q‖^2-A)) * ⟪q, v⟫_ℝ) • J q+
        nativeExteriorGate A q • fderiv ℝ J q v := by
  have hg := (nativeExteriorGate_smooth A).differentiable (by simp) q
  have hj := hJ.differentiable (by simp) q
  have hd := hg.hasFDerivAt.smul hj.hasFDerivAt
  have heq : nativeExteriorFlux A J=nativeExteriorGate (n := n) A • J := by
    funext z
    rfl
  rw [heq,hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,nativeExteriorGate_fderiv_apply]
  exact add_comm _ _

end WeightedCalderon.Extension
