module
public import FullHolderRadialPowerCalculus
/-! The actual open noncritical neighborhood supplied by the normalized
squared-length norm bound. No pointwise positivity certificate for the
perturbed field is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u
variable (X : Type u) [MetricSpace X] [Nonempty X]

theorem holderNormalizedSquaredLength_value (n : ℕ) (a : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 : HolderScalar X a)
    (g : Fin n → HolderScalar X a) (x : X) :
    holderScalarValue X (holderNormalizedSquaredLength X n a g0 inv0 g) x=
      holderScalarValue X inv0 x*
        ((∑ i : Fin n,(holderScalarValue X (g i) x)^2)-
          (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)) := by
  change (holderScalarEvalAlgHom X a x)
    (inv0*(holderSquaredLength X n a g-holderSquaredLength X n a g0))=_
  rw [map_mul,map_sub]
  change holderScalarValue X inv0 x*
    (holderScalarValue X (holderSquaredLength X n a g) x-
      holderScalarValue X (holderSquaredLength X n a g0) x)=_
  rw [holderSquaredLength_value,holderSquaredLength_value]

theorem holderSquaredLength_pos_of_normalized_small (n : ℕ) (a : ℝ)
    (g0 : Fin n → HolderScalar X a) (inv0 : HolderScalar X a)
    (g : Fin n → HolderScalar X a)
    (hz : ‖holderNormalizedSquaredLength X n a g0 inv0 g‖ < 1)
    (x : X)
    (hPos : 0<∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)
    (hInv : holderScalarValue X inv0 x=
      (∑ i : Fin n,(holderScalarValue X (g0 i) x)^2)⁻¹) :
    0<∑ i : Fin n,(holderScalarValue X (g i) x)^2 := by
  let s0 := ∑ i : Fin n,(holderScalarValue X (g0 i) x)^2
  let s := ∑ i : Fin n,(holderScalarValue X (g i) x)^2
  let z := holderNormalizedSquaredLength X n a g0 inv0 g
  have hzval := holderNormalizedSquaredLength_value X n a g0 inv0 g x
  rw [hInv] at hzval
  have hsmall : ‖holderScalarValue X z x‖<1 :=
    (holderScalar_value_bound X z x).trans_lt hz
  have hplus : 0<1+holderScalarValue X z x := by
    have hlow := (abs_lt.mp hsmall).1
    linarith
  have hProduct : s0*(1+holderScalarValue X z x)=s := by
    rw [hzval]
    have hs0 : s0≠0 := hPos.ne'
    calc
      s0*(1+s0⁻¹*(s-s0))=s0+(s0*s0⁻¹)*(s-s0) := by ring
      _=s := by rw [mul_inv_cancel₀ hs0]; ring
  change 0<s
  rw [←hProduct]
  exact mul_pos hPos hplus

end WeightedCalderon.HolderBanach
end
