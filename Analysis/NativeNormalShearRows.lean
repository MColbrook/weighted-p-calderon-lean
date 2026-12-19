module
public import NativeNormalShearLp
public import PDE.Spaces.Sobolev.Calculus.Pullback.FirstOrder.GraphOperator
import Mathlib.Tactic

/-! The genuine bounded first derivative rows of the native normal shear.
These are finite constant linear combinations of actual measure-preserving L2
pullbacks. Their displayed representative identity is proved, not supplied.
Mathlib Lp/CLM proofs and PDEAtlas graph coordinates (Apache-2.0) reused;
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearDerivativeRow (v : EuclideanSpace ℝ (Fin m)) (i : Fin (m+1)) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) →L[ℝ]
      DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
  ∑ j : Fin (m+1), (nativeNormalPointShear v (EuclideanSpace.single i 1)) j •
    ((nativeNormalShearLp v).toContinuousLinearMap.comp
      (wkpCoordinateCLM (singleDerivIndex (m+1) j)))

theorem nativeNormalShearDerivativeRow_ae
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    (nativeNormalShearDerivativeRow v i U : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => ∑ j : Fin (m+1),
          wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x) *
            (nativeNormalPointShear v (EuclideanSpace.single i 1)) j := by
  let c (j : Fin (m+1)) : ℝ :=
    (nativeNormalPointShear v (EuclideanSpace.single i 1)) j
  let q (j : Fin (m+1)) : DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    c j • nativeNormalShearLp v (wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
  have hq (j : Fin (m+1)) :
      (q j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => wkpCoordinateCLM (singleDerivIndex (m+1) j) U
            (nativeNormalPointShear v x) * c j := by
    filter_upwards [Lp.coeFn_smul (c j)
      (nativeNormalShearLp v (wkpCoordinateCLM (singleDerivIndex (m+1) j) U)),
      nativeNormalShearLp_ae v (wkpCoordinateCLM (singleDerivIndex (m+1) j) U)]
        with x hs hp
    change (q j) x = c j •
      nativeNormalShearLp v (wkpCoordinateCLM (singleDerivIndex (m+1) j) U) x at hs
    rw [hs,hp,smul_eq_mul,mul_comm]
  have he : nativeNormalShearDerivativeRow v i U = ∑ j : Fin (m+1), q j := by
    simp only [nativeNormalShearDerivativeRow,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
    rfl
  rw [he]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q,ae_all_iff.mpr hq] with x hs hx
  exact hs.trans (Finset.sum_congr rfl fun j _ => hx j)

end WeightedCalderon.CriticalRegularity
