module

public import NativeReferenceBoundaryBudget
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A genuine boundary-preserving linear shear for normal alignment.
The shear and its inverse are actual continuous linear maps. The normal
coordinate is unchanged, so the closed/upper boundary plane is preserved.
The tangent coefficients are CONSTRUCTED from the real cotangent map M.
Actual adjoint algebra proves that all new tangent covectors are
orthogonal to the original normal covector at the selected center.
No arbitrary-chart alignment, continuity modulus or uniform neighborhood
estimate is supplied or inferred. Those source-family steps are separate.
Reuse pinned finite Euclidean/adjoint linear algebra.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

def boundaryNormalShear {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _-(EuclideanSpace.proj k).smulRight a

theorem boundaryNormalShear_apply {n : ℕ}
    (a x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    boundaryNormalShear a k x=x-x k • a := rfl

theorem boundaryNormalShear_normal_coordinate {n : ℕ}
    (a x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (ha : a k=0) :
    boundaryNormalShear a k x k=x k := by
  change x k-x k*a k=x k
  rw [ha,mul_zero,sub_zero]

theorem boundaryNormalShear_neg_leftInverse {n : ℕ}
    (a x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (ha : a k=0) :
    boundaryNormalShear (-a) k (boundaryNormalShear a k x)=x := by
  rw [boundaryNormalShear_apply,boundaryNormalShear_normal_coordinate a x k ha,
    boundaryNormalShear_apply]
  module

def boundaryNormalShearEquiv {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (k : Fin n) (ha : a k=0) :
    EuclideanSpace ℝ (Fin n)≃L[ℝ]EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := boundaryNormalShear a k
      invFun := boundaryNormalShear (-a) k
      map_add' := (boundaryNormalShear a k).map_add
      map_smul' := (boundaryNormalShear a k).map_smul
      left_inv := fun x => boundaryNormalShear_neg_leftInverse a x k ha
      right_inv := fun x => by
        have hh := boundaryNormalShear_neg_leftInverse (-a) x k (by
          simpa only [PiLp.neg_apply,ha,neg_zero])
        simpa only [neg_neg] using hh }
  continuous_toFun := (boundaryNormalShear a k).continuous
  continuous_invFun := (boundaryNormalShear (-a) k).continuous

theorem boundaryNormalShear_adjoint_single {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (k i : Fin n) :
    (boundaryNormalShear a k).adjoint (EuclideanSpace.single i 1)=
      EuclideanSpace.single i 1-a i • EuclideanSpace.single k 1 := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [boundaryNormalShear_apply,inner_sub_left,inner_smul_left,
    EuclideanSpace.inner_single_left,conj_trivial,one_mul,PiLp.sub_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

def normalAligningTangent {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ :
    EuclideanSpace ℝ (Fin n)≃L[ℝ](Fin n→ℝ)).symm
      (fun i => if i=k then 0 else
        ⟪M (EuclideanSpace.single i 1),M (EuclideanSpace.single k 1)⟫_ℝ/
          ‖M (EuclideanSpace.single k 1)‖^2)

theorem normalAligningTangent_apply {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n)) (k i : Fin n) :
    normalAligningTangent M k i=
      if i=k then 0 else
        ⟪M (EuclideanSpace.single i 1),M (EuclideanSpace.single k 1)⟫_ℝ/
          ‖M (EuclideanSpace.single k 1)‖^2 := rfl

theorem normalAligningTangent_normal_coordinate {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    normalAligningTangent M k k=0 := by
  rw [normalAligningTangent_apply,if_pos rfl]

theorem normalAligningShear_normal_covector {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (M.comp (boundaryNormalShear (normalAligningTangent M k) k).adjoint)
      (EuclideanSpace.single k 1)=M (EuclideanSpace.single k 1) := by
  rw [ContinuousLinearMap.comp_apply,boundaryNormalShear_adjoint_single,
    normalAligningTangent_normal_coordinate,zero_smul,sub_zero]

theorem normalAligningShear_tangent_normal_inner_zero {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)→L[ℝ]EuclideanSpace ℝ (Fin n))
    (k i : Fin n) (hi : i≠k) (hM : M (EuclideanSpace.single k 1)≠0) :
    ⟪(M.comp (boundaryNormalShear (normalAligningTangent M k) k).adjoint)
        (EuclideanSpace.single i 1),
      (M.comp (boundaryNormalShear (normalAligningTangent M k) k).adjoint)
        (EuclideanSpace.single k 1)⟫_ℝ=0 := by
  rw [normalAligningShear_normal_covector,ContinuousLinearMap.comp_apply,
    boundaryNormalShear_adjoint_single,map_sub,map_smul,inner_sub_left,inner_smul_left,
    normalAligningTangent_apply,if_neg hi]
  simp only [conj_trivial,real_inner_self_eq_norm_sq]
  have hn : ‖M (EuclideanSpace.single k 1)‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hM)
  field_simp [hn]
  ring

end WeightedCalderon.CriticalRegularity
