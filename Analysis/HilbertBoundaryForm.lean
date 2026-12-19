module

public import WeightedGradientCompletion

/-!
# Actual bounded symmetric boundary forms from Hilbert minimisers

The operator is a genuine bounded linear map into the strong dual. A real
cutoff map is composed on both slots. The projected form has the exact
extension-independent variational conormal pairing with the unprojected
lift. These general Hilbert facts will be applied to the actual physical
half-Sobolev trace lifting and actual weighted-gradient closure.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.HilbertBoundary

open scoped InnerProductSpace

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inner_map_bound (T : B →L[ℝ] H) (x y : B) :
    ‖⟪T x, T y⟫_ℝ‖ ≤ ‖T‖ ^ 2 * ‖x‖ * ‖y‖ := by
  calc
    _ ≤ ‖T x‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * (‖T‖ * ‖y‖) := mul_le_mul (T.le_opNorm x) (T.le_opNorm y)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

def boundaryForm (T : B →L[ℝ] H) : B →L[ℝ] StrongDual ℝ B :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ⟪T x, T y⟫_ℝ)
      (by intros; simp only [map_add, inner_add_left])
      (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (by intros; simp only [map_add, inner_add_right])
      (by intros; simp only [map_smul, inner_smul_right, smul_eq_mul]))
    (‖T‖ ^ 2) (inner_map_bound T)

theorem boundaryForm_apply (T : B →L[ℝ] H) (x y : B) :
    boundaryForm T x y = ⟪T x, T y⟫_ℝ := rfl

theorem boundaryForm_symmetric (T : B →L[ℝ] H) (x y : B) :
    boundaryForm T x y = boundaryForm T y x := real_inner_comm _ _

theorem boundaryForm_self (T : B →L[ℝ] H) (x : B) : boundaryForm T x x = ‖T x‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

theorem boundaryForm_norm_le (T : B →L[ℝ] H) : ‖boundaryForm T‖ ≤ ‖T‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  intro y
  exact inner_map_bound T x y

/-- The identical real cutoff map is applied on both arguments. -/
def localizedBoundaryForm (T : B →L[ℝ] H) (η : B →L[ℝ] B) : B →L[ℝ] StrongDual ℝ B :=
  boundaryForm (T.comp η)

theorem localizedBoundaryForm_apply (T : B →L[ℝ] H) (η : B →L[ℝ] B) (x y : B) :
    localizedBoundaryForm T η x y = boundaryForm T (η x) (η y) := rfl

theorem localizedBoundaryForm_symmetric (T : B →L[ℝ] H) (η : B →L[ℝ] B) (x y : B) :
    localizedBoundaryForm T η x y = localizedBoundaryForm T η y x := real_inner_comm _ _

theorem localizedBoundaryForm_norm_le (T : B →L[ℝ] H) (η : B →L[ℝ] B) :
    ‖localizedBoundaryForm T η‖ ≤ ‖T‖ ^ 2 * ‖η‖ ^ 2 := by
  apply (boundaryForm_norm_le (T.comp η)).trans
  have h := ContinuousLinearMap.opNorm_comp_le T η
  have hs := mul_self_le_mul_self (norm_nonneg (T.comp η)) h
  nlinarith [norm_nonneg T, norm_nonneg η]

variable [CompleteSpace H]

def projectedBoundaryForm (M : ClosedSubmodule ℝ H) (L : B →L[ℝ] H) :
    B →L[ℝ] StrongDual ℝ B := boundaryForm ((HilbertAffine.residualProjection M).comp L)

theorem projectedBoundaryForm_conormal (M : ClosedSubmodule ℝ H) (L : B →L[ℝ] H) (x y : B) :
    projectedBoundaryForm M L x y = ⟪HilbertAffine.residualProjection M (L x), L y⟫_ℝ := by
  have hm : L y - HilbertAffine.residualProjection M (L y) ∈ M := by
    have h := M.toSubmodule.neg_mem (HilbertAffine.residualProjection_mem M (L y))
    convert! h using 1
    abel
  have horth : ⟪HilbertAffine.residualProjection M (L x),
      L y - HilbertAffine.residualProjection M (L y)⟫_ℝ = 0 := by
    rw [HilbertAffine.residualProjection_formula]
    exact Submodule.starProjection_inner_eq_zero (L x) _ hm
  change ⟪HilbertAffine.residualProjection M (L x), HilbertAffine.residualProjection M (L y)⟫_ℝ = _
  rw [inner_sub_right] at horth
  linarith

theorem projectedBoundaryForm_independent (M : ClosedSubmodule ℝ H) (L K : B →L[ℝ] H)
    (hLK : ∀ x, L x - K x ∈ M) : projectedBoundaryForm M L = projectedBoundaryForm M K := by
  have hmap : (HilbertAffine.residualProjection M).comp L = (HilbertAffine.residualProjection M).comp K := by
    ext x
    exact HilbertAffine.residualProjection_eq_of_sub_mem M _ _ (hLK x)
  unfold projectedBoundaryForm
  rw [hmap]

end WeightedCalderon.HilbertBoundary

end
