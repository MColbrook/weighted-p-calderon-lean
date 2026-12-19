module

public import NormalSkewMatrix
public import NativePositiveMatrixEnergy
public import NativeCoefficientLinearity

/-! Actual native L-infinity reference-normal skew coefficients.
The literal coefficient classes are constructed by genuine Lp algebra.
Their actual AE representatives, norm budget and coercivity follow from
real class representatives and the proved EXACT quadratic cancellation.
The native finite L2 bilinear form has the displayed exact skew expansion.
No symmetry, desired equation or coefficient certificate is asserted in
place of a proof. Reuse attributed native L-infinity multiplication and
Mathlib Lp/finite-inner-product algebra. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

def nativeNormalSkewCoefficient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (k : Fin n) (i j : Fin n) : DerivLp n ∞ Ω :=
  A i j-(if j=k then B i k else 0)+(if i=k then B j k else 0)

theorem nativeNormalSkewCoefficient_apply_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (k i j : Fin n) :
    (nativeNormalSkewCoefficient A B k i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => normalSkewAdjustedMatrix
        (fun a b => A a b x) (fun a => B a k x) k i j := by
  let U : DerivLp n ∞ Ω := if j=k then B i k else 0
  let V : DerivLp n ∞ Ω := if i=k then B j k else 0
  have hU : (U : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => if j=k then B i k x else 0 := by
    by_cases hj : j=k
    · simp only [U,if_pos hj]
      exact Filter.EventuallyEq.rfl
    · simp only [U,if_neg hj]
      exact Lp.coeFn_zero _ _ _
  have hV : (V : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => if i=k then B j k x else 0 := by
    by_cases hi : i=k
    · simp only [V,if_pos hi]
      exact Filter.EventuallyEq.rfl
    · simp only [V,if_neg hi]
      exact Lp.coeFn_zero _ _ _
  filter_upwards [Lp.coeFn_add (A i j-U) V,Lp.coeFn_sub (A i j) U,hU,hV]
    with x hAdd hSub hu hv
  change ((A i j-U)+V) x=normalSkewAdjustedMatrix (fun a b => A a b x) (fun a => B a k x) k i j
  change ((A i j-U)+V) x=(A i j-U) x+V x at hAdd
  change (A i j-U) x=A i j x-U x at hSub
  exact hAdd.trans (congrArg₂ (fun a b : ℝ => a+b)
    (hSub.trans (congrArg (fun t : ℝ => A i j x-t) hu)) hv)

theorem nativeNormalSkewCoefficient_norm_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (k : Fin n) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hA : ∀ i j,‖A i j‖ ≤ Λ) (hB : ∀ i j,‖B i j‖ ≤ Λ) :
    ∀ i j,‖nativeNormalSkewCoefficient A B k i j‖ ≤ 3*Λ := by
  intro i j
  have hu : ‖(if j=k then B i k else 0)‖ ≤ Λ := by
    split_ifs
    · exact hB i k
    · simpa only [norm_zero] using hΛ
  have hv : ‖(if i=k then B j k else 0)‖ ≤ Λ := by
    split_ifs
    · exact hB j k
    · simpa only [norm_zero] using hΛ
  have hAdd := norm_add_le (A i j-(if j=k then B i k else 0)) (if i=k then B j k else 0)
  have hSub := norm_sub_le (A i j) (if j=k then B i k else 0)
  unfold nativeNormalSkewCoefficient
  linarith only [hAdd,hSub,hA i j,hu,hv]

theorem nativeNormalSkewCoefficient_elliptic {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (k : Fin n) {α : ℝ}
    (hA : AEUniformlyElliptic A α) :
    AEUniformlyElliptic (nativeNormalSkewCoefficient A B k) α := by
  refine ⟨hA.1,?_⟩
  have hC := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
    nativeNormalSkewCoefficient_apply_ae A B k i j))
  filter_upwards [hA.2,hC] with x hx hcx
  intro ξ
  have heq : (∑ i,∑ j,nativeNormalSkewCoefficient A B k i j x*ξ j*ξ i)=
      ∑ i,∑ j,A i j x*ξ j*ξ i := by
    calc
      _ = ∑ i,∑ j,normalSkewAdjustedMatrix (fun a b => A a b x) (fun a => B a k x) k i j*ξ j*ξ i :=
        Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by rw [hcx i j]))
      _ = _ := normalSkewAdjustedMatrix_quadratic _ _ k ξ
  exact (hx ξ).trans_eq heq.symm

theorem nativeNormalSkewCoefficient_form {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (k : Fin n)
    (X Y : Fin n → DerivLp n 2 Ω) :
    nativeMatrixBilinear (nativeNormalSkewCoefficient A B k) X Y=
      nativeMatrixBilinear A X Y-
        (∑ i,⟪multiplicationCoefficientOperator B i k (X k),Y i⟫_ℝ)+
          ∑ i,⟪multiplicationCoefficientOperator B i k (X i),Y k⟫_ℝ := by
  classical
  have hterm (i j : Fin n) :
      ⟪multiplicationCoefficientOperator (nativeNormalSkewCoefficient A B k) i j (X j),Y i⟫_ℝ=
        ⟪multiplicationCoefficientOperator A i j (X j),Y i⟫_ℝ-
          (if j=k then ⟪multiplicationCoefficientOperator B i k (X j),Y i⟫_ℝ else 0)+
            (if i=k then ⟪multiplicationCoefficientOperator B j k (X j),Y i⟫_ℝ else 0) := by
    by_cases hj : j=k <;> by_cases hi : i=k <;>
      simp only [nativeNormalSkewCoefficient,multiplicationCoefficientOperator,
        hj,hi,ite_true,ite_false,native_Linfty_mul_add_left,native_Linfty_mul_sub_left,native_Linfty_mul_zero_left,
        inner_add_left,inner_sub_left,inner_zero_left,sub_zero,add_zero]
  have hleft : (∑ i : Fin n,∑ j : Fin n,
      if j=k then ⟪multiplicationCoefficientOperator B i k (X j),Y i⟫_ℝ else 0)=
        ∑ i,⟪multiplicationCoefficientOperator B i k (X k),Y i⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hright : (∑ i : Fin n,∑ j : Fin n,
      if i=k then ⟪multiplicationCoefficientOperator B j k (X j),Y i⟫_ℝ else 0)=
        ∑ j,⟪multiplicationCoefficientOperator B j k (X j),Y k⟫_ℝ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  calc
    _ = ∑ i,∑ j,(⟪multiplicationCoefficientOperator A i j (X j),Y i⟫_ℝ-
        (if j=k then ⟪multiplicationCoefficientOperator B i k (X j),Y i⟫_ℝ else 0)+
          (if i=k then ⟪multiplicationCoefficientOperator B j k (X j),Y i⟫_ℝ else 0)) :=
      Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hterm i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [hleft,hright]
      rfl

end WeightedCalderon.CriticalRegularity
