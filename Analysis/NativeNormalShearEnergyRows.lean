module
public import NativeNormalShearGradientInverse
import Mathlib.Tactic

/-! True transformed coefficient operators and forcing, and exact row pairings
of genuine weak gradients. The congruence is derived using actual inverse
H1 coordinates, L-infinity/L2 multiplication and the true L2 isometry.
No transformed weak equation or ellipticity conclusion is assumed here.
Codex AI; Mathlib/PDEAtlas Apache-2.0 Lp/CLM proofs reused. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeNormalShearCoefficientOperator
    (v : EuclideanSpace ℝ (Fin m))
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1))) :
    Fin (m+1) → Fin (m+1) →
      (DerivLp (m+1) 2 (HalfSpace.upper (m+1)) →L[ℝ]
        DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :=
  fun i j => ∑ k : Fin (m+1), ∑ l : Fin (m+1),
    (nativeNormalShearMatrix (-v) i k*nativeNormalShearMatrix (-v) j l) •
      mulLpLeft (nativeNormalShearLp v (a k l))

def nativeNormalShearForcing
    (v : EuclideanSpace ℝ (Fin m))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :
    Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
  fun i => ∑ k : Fin (m+1), nativeNormalShearMatrix (-v) i k •
    nativeNormalShearLp v (F k)

theorem native_normal_shear_energy_pair_row
    (v : EuclideanSpace ℝ (Fin m))
    (a : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k l : Fin (m+1)) :
    ⟪a • wkpCoordinateCLM (singleDerivIndex (m+1) l) U,
      wkpCoordinateCLM (singleDerivIndex (m+1) k) V⟫_ℝ =
    ∑ i : Fin (m+1), ∑ j : Fin (m+1),
      (nativeNormalShearMatrix (-v) i k*nativeNormalShearMatrix (-v) j l) *
        ⟪nativeNormalShearLp v a •
            wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U),
          wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V)⟫_ℝ := by
  rw [← nativeNormalShearLp_inner v
    (a • wkpCoordinateCLM (singleDerivIndex (m+1) l) U)
    (wkpCoordinateCLM (singleDerivIndex (m+1) k) V),
    nativeNormalShearLp_product,nativeNormalShearH1_gradient_inverse,
    nativeNormalShearH1_gradient_inverse]
  change ⟪(mulLpLeft (nativeNormalShearLp v a))
      (∑ j : Fin (m+1), nativeNormalShearMatrix (-v) j l •
        wkpCoordinateCLM (singleDerivIndex (m+1) j) (nativeNormalShearH1 v U)),
      (∑ i : Fin (m+1), nativeNormalShearMatrix (-v) i k •
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V))⟫_ℝ = _
  simp only [map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_left,inner_smul_right,Finset.mul_sum,mulLpLeft_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem native_normal_shear_forcing_pair_row
    (v : EuclideanSpace ℝ (Fin m))
    (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (k : Fin (m+1)) :
    ⟪F,wkpCoordinateCLM (singleDerivIndex (m+1) k) V⟫_ℝ =
    ∑ i : Fin (m+1), nativeNormalShearMatrix (-v) i k *
      ⟪nativeNormalShearLp v F,
        wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V)⟫_ℝ := by
  rw [← nativeNormalShearLp_inner v F
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) V),
    nativeNormalShearH1_gradient_inverse,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_smul_right _ _ _

theorem native_normal_shear_forcing_pairing
    (v : EuclideanSpace ℝ (Fin m))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    ∑ i : Fin (m+1), ⟪nativeNormalShearForcing v F i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v V)⟫_ℝ =
    ∑ k : Fin (m+1), ⟪F k,wkpCoordinateCLM (singleDerivIndex (m+1) k) V⟫_ℝ := by
  simp only [nativeNormalShearForcing,sum_inner,real_inner_smul_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact (native_normal_shear_forcing_pair_row v (F k) V k).symm

end WeightedCalderon.CriticalRegularity
