module

public import NativeFullNormalMatrix

/-! Literal L2 primitive rows of the actual full-normal skew equation.
The genuine native coefficient algebra and the already derived main/reference
weak-chain rows prove C*DN+F=D_n(Q-S)+e_n*(f+div S). No primitive-row identity,
PDE, conormal law, trace or norm estimate is supplied in its place. Generic
chain rows are explicit here; the actual source constructors already derive
them for the same Q/S/N/H fields. This exposes the zero-trace DIFFERENCE
needed in the genuine boundary cutoff calculation.
Reuse attributed actual Lp multiplier linearity and full-normal load.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

theorem nativeNormalSkewCoefficient_row {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n→Fin n→DerivLp n ∞ Ω) (k i : Fin n)
    (X : Fin n→DerivLp n 2 Ω) :
    (∑ j,multiplicationCoefficientOperator (nativeNormalSkewCoefficient A B k) i j (X j))=
      (∑ j,multiplicationCoefficientOperator A i j (X j))-
        multiplicationCoefficientOperator B i k (X k)+
        (if i=k then ∑ j,multiplicationCoefficientOperator B j k (X j) else 0) := by
  classical
  have ht (j : Fin n) :
      multiplicationCoefficientOperator (nativeNormalSkewCoefficient A B k) i j (X j)=
        multiplicationCoefficientOperator A i j (X j)-
          (if j=k then multiplicationCoefficientOperator B i k (X j) else 0)+
          (if i=k then multiplicationCoefficientOperator B j k (X j) else 0) := by
    by_cases hj : j=k <;> by_cases hi : i=k <;>
      simp only [nativeNormalSkewCoefficient,multiplicationCoefficientOperator,
        hj,hi,ite_true,ite_false,native_Linfty_mul_add_left,native_Linfty_mul_sub_left,
        native_Linfty_mul_zero_left,sub_zero,add_zero]
  simp only [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq']
  by_cases hi : i=k <;> simp only [hi,ite_true,ite_false,Finset.sum_const_zero,
    Finset.mem_univ,ite_true]

theorem native_full_normal_flux_row_as_difference {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n→Fin n→DerivLp n ∞ Ω)
    (Q S : Fin n→WkpSpaceOn n 1 2 Ω) (N : WkpSpaceOn n 1 2 Ω)
    (H : WkpSpaceOn n 2 2 Ω) (f : DerivLp n 2 Ω)
    (GQ GS : Fin n→Fin n→DerivLp n 2 Ω) (k : Fin n)
    (hmain : ∀ i,wkpCoordinateCLM (singleDerivIndex n k) (Q i)=
      (∑ j,multiplicationCoefficientOperator A i j
        (wkpCoordinateCLM (singleDerivIndex n j) N))+GQ i k)
    (href : ∀ i l,wkpCoordinateCLM (singleDerivIndex n l) (S i)=
      multiplicationCoefficientOperator B i k (wkpCoordinateCLM (singleDerivIndex n l) N)+
        (∑ j,multiplicationCoefficientOperator B i j (nativeTangentDatumRow H k l j))+GS i l)
    (i : Fin n) :
    (∑ j,multiplicationCoefficientOperator (nativeNormalSkewCoefficient A B k) i j
      (wkpCoordinateCLM (singleDerivIndex n j) N))+
      nativeFullNormalLoad B H f GQ GS k i=
      wkpCoordinateCLM (singleDerivIndex n k) (Q i-S i)+
        (if i=k then f+∑ l,wkpCoordinateCLM (singleDerivIndex n l) (S l) else 0) := by
  have hdiv : (∑ l,wkpCoordinateCLM (singleDerivIndex n l) (S l))=
      (∑ l,multiplicationCoefficientOperator B l k
        (wkpCoordinateCLM (singleDerivIndex n l) N))+
      (∑ l,∑ j,multiplicationCoefficientOperator B l j (nativeTangentDatumRow H k l j))+
      (∑ l,GS l l) := by
    simp only [href,Finset.sum_add_distrib]
  rw [nativeNormalSkewCoefficient_row,map_sub,hmain,href,hdiv]
  unfold nativeFullNormalLoad
  by_cases hi : i=k <;> simp only [hi,ite_true,ite_false] <;> abel

end WeightedCalderon.CriticalRegularity
