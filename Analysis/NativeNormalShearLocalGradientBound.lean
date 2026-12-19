module
public import NativeShearedOddGradientEnergy
/-! Actual local weak-gradient bounds under the native normal shear.
The exact AE chain rule and measure-preserving pullback retain the real
Sobolev graph. Constants follow from genuine matrix entry/operator bounds.
Codex AI; attributed native chain/geometry and Mathlib finite norms. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearH1_local_gradient_bound
    (v z : EuclideanSpace ℝ (Fin m)) (R B0 : ℝ) (hR : 0 < R) (hB0 : 0 ≤ B0)
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hBound : ∀ j : Fin (m+1),
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) R →
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) U x‖ ≤ B0) :
    ∀ i : Fin (m+1),
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v) →
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v U) x‖ ≤
            ((m+1 : ℕ) : ℝ)*nativeNormalShearRadiusFactor v*B0 := by
  classical
  let P := joinTangentialNormal (z,(0 : ℝ))
  let L := nativeNormalShearRadiusFactor v
  have hPull (j : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        nativeNormalPointShear v x∈ball P R →
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x)‖ ≤ B0 :=
    (nativeNormalPointShear_measurePreserving_upper v).quasiMeasurePreserving.ae (hBound j)
  have hAll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      ∀ j : Fin (m+1),nativeNormalPointShear v x∈ball P R →
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x)‖ ≤ B0 :=
    Filter.eventually_all.2 hPull
  intro i
  filter_upwards [nativeNormalShearH1_derivative_ae v U i,hAll] with x he hb hx
  have hxMap : nativeNormalPointShear v x∈ball P R := by
    apply lt_of_le_of_lt (nativeNormalPointShear_dist_face_le v z x)
    have hh := (lt_div_iff₀ (nativeNormalShearRadiusFactor_pos v)).mp hx
    nlinarith only [hh]
  have hc (j : Fin (m+1)) :
      ‖(nativeNormalPointShear v (EuclideanSpace.single i (1 : ℝ))) j‖ ≤ L :=
    nativeNormalShearMatrix_entry_norm_le_radius v j i
  rw [he]
  calc
    _ ≤ ∑ j : Fin (m+1),
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x) *
          (nativeNormalPointShear v (EuclideanSpace.single i (1 : ℝ))) j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin (m+1),B0*L := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hb j hxMap) (hc j) (norm_nonneg _) hB0
    _ = ((m+1 : ℕ) : ℝ)*nativeNormalShearRadiusFactor v*B0 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp only [L]
      ring

end WeightedCalderon.CriticalRegularity
end
