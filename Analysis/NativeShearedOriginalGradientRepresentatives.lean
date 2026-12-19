module
public import NativeNormalShearGradientInverse
public import NativeNormalShearH10
public import NativeParityLpProduct
public import NativeOddH10Reflection
import Mathlib.Tactic

/-! The original weak gradient, after the ACTUAL normal shear, is recovered
pointwise AE from the actual odd-reflected/sheared H10 graph by the literal
inverse matrix. Genuine measure-preserving AE composition, inverse H1 graphs
and the true upper restriction of the odd reflection supply every identity.
No pointwise inverse-gradient or boundary value is assumed.
Reuse: attributed pinned Mathlib/PDEAtlas Sobolev/reflection and project actual
shear proofs. New representative assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nativeOddH10_coordinate_upper_ae
    {n : ℕ} [Fact (0 < n)] (U : H10SpaceOn n (HalfSpace.upper n)) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) :
      EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)]
        (wkpCoordinateCLM (singleDerivIndex n i)
          (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let b := decide (i = PDE.Common.lastIndex (n := n))
  let q := wkpCoordinateCLM (singleDerivIndex n i)
    (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))
  have hc : wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) =
      nativeParityExtend b q := by
    rw [nativeOddH10_coordinate]
    by_cases hi : i = PDE.Common.lastIndex (n := n) <;>
      simp [b,hi,nativeParityExtend,q]
  have he := nativeParityExtend_piecewise_of_ae_eq b q
    (fun x => q x) Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_of_ae he,
    ae_restrict_mem (HalfSpace.measurableSet_upper n)] with x hx hxU
  change (wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U)) x = q x
  rw [hc,hx,if_pos hxU]

theorem nativeNormalShearH10_original_gradient_ae
    {m : ℕ} (v : EuclideanSpace ℝ (Fin m))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1))) (k : Fin (m+1)) :
    (fun y => wkpCoordinateCLM (singleDerivIndex (m+1) k)
      (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (nativeNormalPointShear v y))
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        (fun y => ∑ j : Fin (m+1),
          wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (nativeOddH10 (nativeNormalShearH10 v U)) y *
              nativeNormalShearMatrix (-v) j k) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  have hd := nativeNormalShearH1_derivative_ae (-v)
    (nativeNormalShearH1 v
      (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) k
  rw [nativeNormalShearH1_neg_left] at hd
  have hpull := (nativeNormalPointShear_measurePreserving_upper v).quasiMeasurePreserving.ae hd
  have hOdd (j : Fin (m+1)) :=
    nativeOddH10_coordinate_upper_ae (nativeNormalShearH10 v U) j
  filter_upwards [hpull,ae_all_iff.mpr hOdd] with y hy ho
  rw [hy]
  simp only [nativeNormalPointShear_neg_apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  change wkpCoordinateCLM (singleDerivIndex (m+1) j)
      (nativeNormalShearH1 v
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) y *
          (nativeNormalPointShear (-v) (EuclideanSpace.single k 1)) j =
    wkpCoordinateCLM (singleDerivIndex (m+1) j)
      (nativeOddH10 (nativeNormalShearH10 v U)) y *
        (nativeNormalPointShear (-v) (EuclideanSpace.single k 1)) j
  rw [ho j,nativeNormalShearH10_coe]

end WeightedCalderon.CriticalRegularity
