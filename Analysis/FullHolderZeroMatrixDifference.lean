module
public import FullHolderMatrixDivergenceLinearOperator
/-! Opaque difference and its actual scalar/operator laws in the light
coordinate context. Broad native proofs need no AddGroup synthesis on the
nested full zero-boundary Holder submodule. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

def fullHolderZeroDifference
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ) (B : Set X)
    (f g : fullHolder2ZeroBoundary X n r Ω hΩ a B) :
    fullHolder2ZeroBoundary X n r Ω hΩ a B := f-g

theorem fullHolderZeroDifference_scalar
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ) (B : Set X)
    (f g : fullHolder2ZeroBoundary X n r Ω hΩ a B) (x : X) :
    holderScalarValue X (fullHolderZeroDifference X n r Ω hΩ a B f g).val.val.1 x=
      holderScalarValue X f.val.val.1 x-holderScalarValue X g.val.val.1 x := rfl

theorem fullHolderZeroDifference_gradient
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ) (B : Set X)
    (f g : fullHolder2ZeroBoundary X n r Ω hΩ a B) (j : Fin n) (x : X) :
    holderScalarValue X
        ((fullHolderZeroDifference X n r Ω hΩ a B f g).val.val.2.1 j) x=
      holderScalarValue X (f.val.val.2.1 j) x-holderScalarValue X (g.val.val.2.1 j) x := rfl

theorem fullHolderZeroDifference_hessian
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ) (B : Set X)
    (f g : fullHolder2ZeroBoundary X n r Ω hΩ a B) (j i : Fin n) (x : X) :
    holderScalarValue X
        ((fullHolderZeroDifference X n r Ω hΩ a B f g).val.val.2.2 j i) x=
      holderScalarValue X (f.val.val.2.2 j i) x-holderScalarValue X (g.val.val.2.2 j i) x := rfl

theorem fullHolderZeroDifference_in_kernel_of_image_eq
    (X : Type u) [MetricSpace X] (n : ℕ)
    (r : EuclideanSpace ℝ (Fin n) → X)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (a : ℝ) (B : Set X)
    (Ar dAr : Fin n → Fin n → HolderScalar X a)
    (f g : fullHolder2ZeroBoundary X n r Ω hΩ a B)
    (hfg : holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr f=
      holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr g) :
    holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr
      (fullHolderZeroDifference X n r Ω hΩ a B f g)=0 := by
  apply holderScalar_value_injective X a
  funext x
  letI : Nonempty X := ⟨x⟩
  change holderScalarValue X
    (holderZeroMatrixDivergenceCLM X n r Ω hΩ a B Ar dAr
      (fullHolderZeroDifference X n r Ω hΩ a B f g)) x=0
  have he := congrArg (fun q : HolderScalar X a => holderScalarValue X q x) hfg
  rw [holderZeroMatrixDivergenceCLM_value,holderZeroMatrixDivergenceCLM_value] at he
  rw [holderZeroMatrixDivergenceCLM_value]
  simp only [fullHolderZeroDifference_gradient,fullHolderZeroDifference_hessian]
  simpa only [mul_sub,sub_add_sub_comm,Finset.sum_sub_distrib] using (sub_eq_zero.mpr he)

end WeightedCalderon.HolderBanach
end
