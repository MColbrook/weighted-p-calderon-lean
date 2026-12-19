module
public import FullHolderBinomialCalculus
/-! Actual smooth radial power/flux maps on the full Holder Banach algebra,
near a noncritical background. The fixed reciprocal and background power
are pointwise readings, not a differentiability premise. New: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X] [Nonempty X]

def holderSquaredLength (n : ℕ) (a : ℝ) (g : Fin n → HolderScalar X a) :
    HolderScalar X a := ∑ i : Fin n, g i*g i

@[simp] theorem holderSquaredLength_value (n : ℕ) (a : ℝ)
    (g : Fin n → HolderScalar X a) (x : X) :
    holderScalarValue X (holderSquaredLength X n a g) x=
      ∑ i : Fin n,(holderScalarValue X (g i) x)^2 := by
  change (holderScalarEvalAlgHom X a x) (∑ i : Fin n,g i*g i)=_
  simp only [map_sum,map_mul]
  simp [holderScalarEvalAlgHom,holderScalarValue,pow_two]

theorem holderSquaredLength_contDiff (n : ℕ) (a : ℝ) :
    ContDiff ℝ ⊤ (holderSquaredLength X n a) := by
  unfold holderSquaredLength
  fun_prop

def holderNormalizedSquaredLength (n : ℕ) (a : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 : HolderScalar X a)
    (g : Fin n → HolderScalar X a) : HolderScalar X a :=
  inv0*(holderSquaredLength X n a g-holderSquaredLength X n a g0)

theorem holderNormalizedSquaredLength_contDiff (n : ℕ) (a : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 : HolderScalar X a) :
    ContDiff ℝ ⊤ (holderNormalizedSquaredLength X n a g0 inv0) := by
  unfold holderNormalizedSquaredLength
  exact contDiff_const.mul ((holderSquaredLength_contDiff X n a).sub contDiff_const)

@[simp] theorem holderNormalizedSquaredLength_self (n : ℕ) (a : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 : HolderScalar X a) :
    holderNormalizedSquaredLength X n a g0 inv0 g0=0 := by
  simp [holderNormalizedSquaredLength]

def holderRadialPower (n : ℕ) (a b : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 pow0 : HolderScalar X a)
    (g : Fin n → HolderScalar X a) : HolderScalar X a :=
  pow0*holderBinomialPower X a b (holderNormalizedSquaredLength X n a g0 inv0 g)

theorem holderRadialPower_contDiffAt (n : ℕ) (a b : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 pow0 : HolderScalar X a)
    (g : Fin n → HolderScalar X a)
    (hg : ‖holderNormalizedSquaredLength X n a g0 inv0 g‖<1) :
    ContDiffAt ℝ ⊤ (holderRadialPower X n a b g0 inv0 pow0) g := by
  exact contDiffAt_const.mul
    ((holderBinomialPower_contDiffAt X a b _ hg).comp g
      (holderNormalizedSquaredLength_contDiff X n a g0 inv0).contDiffAt)

theorem holderRadialPower_contDiffAt_background (n : ℕ) (a b : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 pow0 : HolderScalar X a) :
    ContDiffAt ℝ ⊤ (holderRadialPower X n a b g0 inv0 pow0) g0 := by
  apply holderRadialPower_contDiffAt
  simp

theorem holderRadialPower_value (n : ℕ) (a b : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 pow0 : HolderScalar X a)
    (g : Fin n → HolderScalar X a)
    (hg : ‖holderNormalizedSquaredLength X n a g0 inv0 g‖<1)
    (x : X)
    (hPos : 0<∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)
    (hInv : holderScalarValue X inv0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)⁻¹)
    (hPow : holderScalarValue X pow0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)^b) :
    holderScalarValue X (holderRadialPower X n a b g0 inv0 pow0 g) x=
      (∑ i : Fin n,(holderScalarValue X (g i) x)^2)^b := by
  let s0 := ∑ i : Fin n,(holderScalarValue X (g0 i) x)^2
  let s := ∑ i : Fin n,(holderScalarValue X (g i) x)^2
  let z := holderNormalizedSquaredLength X n a g0 inv0 g
  have hz : ‖holderScalarValue X z x‖<1 :=
    (holderScalar_value_bound X z x).trans_lt hg
  have hzpos : 0<1+holderScalarValue X z x := by
    have hz' := (abs_lt.mp hz).1
    linarith
  have hzval : holderScalarValue X z x=s0⁻¹*(s-s0) := by
    change (holderScalarEvalAlgHom X a x)
      (inv0*(holderSquaredLength X n a g-holderSquaredLength X n a g0))=_
    rw [map_mul,map_sub]
    change holderScalarValue X inv0 x*
      (holderScalarValue X (holderSquaredLength X n a g) x-
        holderScalarValue X (holderSquaredLength X n a g0) x)=_
    rw [holderSquaredLength_value,holderSquaredLength_value,hInv]
  have hprod : s0*(1+holderScalarValue X z x)=s := by
    rw [hzval]
    have hs0 : s0≠0 := hPos.ne'
    calc
      s0*(1+s0⁻¹*(s-s0))=s0+(s0*s0⁻¹)*(s-s0) := by ring
      _=s := by rw [mul_inv_cancel₀ hs0]; ring
  change holderScalarValue X
    (pow0*holderBinomialPower X a b z) x=_
  rw [holderScalar_mul_value,holderBinomialPower_value X a b z hg x,hPow]
  rw [←Real.mul_rpow hPos.le hzpos.le]
  rw [hprod]

end WeightedCalderon.HolderBanach
end
