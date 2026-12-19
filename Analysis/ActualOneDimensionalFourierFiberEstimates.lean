module
public import ProductEllipticEstimate
/-! Literal one-dimensional Fourier fiber D118-D121 on genuine compact smooth
tests and Lebesgue L2. ALL mu>=0, including ZERO; constants depend only on the
true coefficient lower/upper bounds, with no derivative of k.
Codex AI. Reuses attributed compact-test IBP and L2 realization. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CompactTest
open MeasureTheory Set WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : TopologicalSpace.Opens (Space 1)}

def actualOneDimensionalFourierFiber (h μ : ℝ)
    (k : Space 1 → ℝ) (hk : ContDiff ℝ ∞ k) :
    SmoothTest Ω →ₗ[ℝ] SmoothTest Ω :=
  (-h^2) • (coordinateTestDerivative (0 : Fin 1)).comp
      (coordinateTestDerivative (0 : Fin 1)) +
    μ • multiplier k hk

theorem actualOneDimensionalFourierFiber_energy
    (h μ : ℝ) (k : Space 1 → ℝ) (hk : ContDiff ℝ ∞ k)
    (v : SmoothTest Ω) :
    pairing (actualOneDimensionalFourierFiber h μ k hk v) v =
      h^2*pairing (coordinateTestDerivative 0 v) (coordinateTestDerivative 0 v)+
      μ*pairing (multiplier k hk v) v := by
  have hi := pairing_derivative (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    v (coordinateTestDerivative 0 v)
  change pairing v (coordinateTestDerivative 0 (coordinateTestDerivative 0 v))=
    -pairing (coordinateTestDerivative 0 v) (coordinateTestDerivative 0 v) at hi
  have hFlip : pairing (coordinateTestDerivative 0 (coordinateTestDerivative 0 v)) v=
      pairing v (coordinateTestDerivative 0 (coordinateTestDerivative 0 v)) := by
    rw [← toL2_inner,← toL2_inner]
    exact real_inner_comm _ _
  change pairing ((-h^2) • coordinateTestDerivative 0 (coordinateTestDerivative 0 v)+
    μ • multiplier k hk v) v=_
  rw [pairing_add_left,pairing_smul_left,pairing_smul_left,
    hFlip,hi]
  ring

theorem actualOneDimensionalFourierFiber_estimates
    (h μ : ℝ) (hμ : 0≤μ)
    (k : Space 1 → ℝ) (hk : ContDiff ℝ ∞ k)
    (κ C : ℝ) (hκ : 0<κ) (hC : 0≤C)
    (hlower : ∀ x,κ≤k x) (hupper : ∀ x,|k x|≤C) (v : SmoothTest Ω) :
    (μ*κ*‖toL2 v‖^2 ≤ pairing (actualOneDimensionalFourierFiber h μ k hk v) v ∧
      pairing (actualOneDimensionalFourierFiber h μ k hk v) v ≤
        ‖toL2 (actualOneDimensionalFourierFiber h μ k hk v)‖*‖toL2 v‖) ∧
    μ*‖toL2 v‖ ≤ κ⁻¹*‖toL2 (actualOneDimensionalFourierFiber h μ k hk v)‖ ∧
    ‖toL2 (h^2 • coordinateTestDerivative 0 (coordinateTestDerivative 0 v))‖ ≤
      (1+C/κ)*‖toL2 (actualOneDimensionalFourierFiber h μ k hk v)‖ ∧
    μ*‖toL2 (h • coordinateTestDerivative 0 v)‖^2 ≤
      κ⁻¹*‖toL2 (actualOneDimensionalFourierFiber h μ k hk v)‖^2 := by
  let L := actualOneDimensionalFourierFiber h μ k hk v
  let d := coordinateTestDerivative (0 : Fin 1) v
  have hEnergy : pairing L v=h^2*pairing d d+μ*pairing (multiplier k hk v) v :=
    actualOneDimensionalFourierFiber_energy h μ k hk v
  have hm := pairing_weighted_lower k hk κ hlower v
  have hgrad : 0≤h^2*pairing d d :=
    mul_nonneg (sq_nonneg _) (pairing_self_nonneg _)
  have hLower : μ*κ*‖toL2 v‖^2≤pairing L v := by
    calc
      μ*κ*‖toL2 v‖^2=μ*(κ*pairing v v) := by rw [toL2_norm_sq]; ring
      _≤μ*pairing (multiplier k hk v) v := mul_le_mul_of_nonneg_left hm hμ
      _≤h^2*pairing d d+μ*pairing (multiplier k hk v) v :=
        le_add_of_nonneg_left hgrad
      _=pairing L v := hEnergy.symm
  have hUpper : pairing L v≤‖toL2 L‖*‖toL2 v‖ := toL2_pairing_le L v
  have hValue : μ*‖toL2 v‖≤κ⁻¹*‖toL2 L‖ := by
    by_cases hv : ‖toL2 v‖=0
    · rw [hv,mul_zero]; positivity
    · have hvpos : 0<‖toL2 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      have hCancel : μ*κ*‖toL2 v‖≤‖toL2 L‖ := by
        by_contra hbad
        have hPos : 0<(μ*κ*‖toL2 v‖-‖toL2 L‖)*‖toL2 v‖ :=
          mul_pos (sub_pos.mpr (lt_of_not_ge hbad)) hvpos
        nlinarith only [hLower,hUpper,hPos]
      have hDiv : μ*‖toL2 v‖≤‖toL2 L‖/κ := by
        apply (le_div_iff₀ hκ).mpr
        calc
          (μ*‖toL2 v‖)*κ=μ*κ*‖toL2 v‖ := by ring
          _≤_ := hCancel
      simpa only [div_eq_mul_inv,mul_comm] using hDiv
  have hSecond : ‖toL2 (h^2 • coordinateTestDerivative 0 d)‖ ≤
      (1+C/κ)*‖toL2 L‖ := by
    have hMult := toL2_multiplier_norm_le k hk C hC (fun x _ => hupper x) v
    have hEq : h^2 • coordinateTestDerivative 0 d=μ • multiplier k hk v-L := by
      change h^2 • coordinateTestDerivative 0 d=μ • multiplier k hk v-
        ((-h^2) • coordinateTestDerivative 0 d+μ • multiplier k hk v)
      rw [neg_smul]
      abel
    rw [hEq,map_sub]
    calc
      _≤‖toL2 (μ • multiplier k hk v)‖+‖toL2 L‖ := norm_sub_le _ _
      _=μ*‖toL2 (multiplier k hk v)‖+‖toL2 L‖ := by
        rw [map_smul,norm_smul,Real.norm_of_nonneg hμ]
      _≤μ*(C*‖toL2 v‖)+‖toL2 L‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hMult hμ) le_rfl
      _=C*(μ*‖toL2 v‖)+‖toL2 L‖ := by ring
      _≤C*(κ⁻¹*‖toL2 L‖)+‖toL2 L‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hValue hC) le_rfl
      _=_ := by rw [div_eq_mul_inv]; ring
  have hWeighted : 0≤pairing (multiplier k hk v) v :=
    (mul_nonneg hκ.le (pairing_self_nonneg v)).trans hm
  have hGrad : ‖toL2 (h • d)‖^2≤pairing L v := by
    rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,toL2_norm_sq,hEnergy]
    exact le_add_of_nonneg_right (mul_nonneg hμ hWeighted)
  refine ⟨⟨hLower,hUpper⟩,hValue,hSecond,?_⟩
  calc
    μ*‖toL2 (h • d)‖^2≤μ*pairing L v := mul_le_mul_of_nonneg_left hGrad hμ
    _≤μ*(‖toL2 L‖*‖toL2 v‖) := mul_le_mul_of_nonneg_left hUpper hμ
    _=‖toL2 L‖*(μ*‖toL2 v‖) := by ring
    _≤‖toL2 L‖*(κ⁻¹*‖toL2 L‖) :=
      mul_le_mul_of_nonneg_left hValue (norm_nonneg _)
    _=_ := by ring

end WeightedCalderon.CompactTest
end
