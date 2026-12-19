module

public import WeightedAdjointPositionDerivative

/-! A genuine first-jet budget for the actual weighted adjoint transform.
The bound is derived from the three Frechet product/chain terms; no
position derivative estimate is supplied. This generic calculus lemma
will be applied to compact chart jets and constitutive-relative bounds.
Reuse attributed actual adjoint/chain identity and Mathlib operator
norm and triangle inequalities. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open scoped InnerProductSpace ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem norm_fderiv_weighted_adjoint_flux_position_le {n : ℕ}
    (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y z v : EuclideanSpace ℝ (Fin n))
    (hS : DifferentiableAt ℝ S y) (hM : DifferentiableAt ℝ M y)
    (hJ : DifferentiableAt ℝ J (M y z))
    (B F T : ℝ) (hB : 0 ≤ B) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hS0 : ‖S y‖≤B) (hS1 : ‖fderiv ℝ S y‖≤B)
    (hM0 : ‖M y‖≤B) (hM1 : ‖fderiv ℝ M y‖≤B)
    (hJ0 : ‖J (M y z)‖≤F) (hJ1 : ‖fderiv ℝ J (M y z)‖≤T) :
    ‖fderiv ℝ (fun x => S x • (M x).adjoint (J (M x z))) y v‖≤
      (2*B^2*F+B^3*T*‖z‖)*‖v‖ := by
  have hMa : ‖(M y).adjoint‖≤B := by
    rw [LinearIsometryEquiv.norm_map]
    exact hM0
  have hDv : ‖fderiv ℝ M y v‖≤B*‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
  have hDva : ‖(fderiv ℝ M y v).adjoint‖≤B*‖v‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact hDv
  have hSv : ‖fderiv ℝ S y v‖≤B*‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hS1 (norm_nonneg _))
  have hq : ‖(M y).adjoint (J (M y z))‖≤B*F :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hMa hJ0 (norm_nonneg _) hB)
  have hqv : ‖(fderiv ℝ M y v).adjoint (J (M y z))‖≤(B*‖v‖)*F :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hDva hJ0 (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
  have hzv : ‖(fderiv ℝ M y v) z‖≤(B*‖v‖)*‖z‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hDv (norm_nonneg _))
  have hJv : ‖fderiv ℝ J (M y z) ((fderiv ℝ M y v) z)‖≤T*((B*‖v‖)*‖z‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hJ1 hzv (norm_nonneg _) hT)
  have hlast : ‖(M y).adjoint (fderiv ℝ J (M y z) ((fderiv ℝ M y v) z))‖≤
      B*(T*((B*‖v‖)*‖z‖)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hMa hJv (norm_nonneg _) hB)
  have h1 : ‖(fderiv ℝ S y v) • (M y).adjoint (J (M y z))‖≤(B*‖v‖)*(B*F) := by
    rw [norm_smul]
    exact mul_le_mul hSv hq (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))
  have h2 : ‖S y • (fderiv ℝ M y v).adjoint (J (M y z))‖≤B*((B*‖v‖)*F) := by
    rw [norm_smul]
    exact mul_le_mul hS0 hqv (norm_nonneg _) hB
  have h3 : ‖S y • (M y).adjoint (fderiv ℝ J (M y z) ((fderiv ℝ M y v) z))‖≤
      B*(B*(T*((B*‖v‖)*‖z‖))) := by
    rw [norm_smul]
    exact mul_le_mul hS0 hlast (norm_nonneg _) hB
  rw [fderiv_weighted_adjoint_flux_position S M J y z v hS hM hJ,smul_add]
  calc
    _ ≤ ‖(fderiv ℝ S y v) • (M y).adjoint (J (M y z))‖+
        (‖S y • (fderiv ℝ M y v).adjoint (J (M y z))‖+
        ‖S y • (M y).adjoint (fderiv ℝ J (M y z) ((fderiv ℝ M y v) z))‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (B*‖v‖)*(B*F)+(B*((B*‖v‖)*F)+B*(B*(T*((B*‖v‖)*‖z‖)))) :=
      add_le_add h1 (add_le_add h2 h3)
    _ = _ := by ring

end WeightedCalderon.CriticalRegularity
