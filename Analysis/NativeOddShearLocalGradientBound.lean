module
public import NativeNormalShearLocalGradientBound
public import NativeParityLocalNormBound
/-! Bounds for the SAME actual odd/sheared H10 gradient, derived from
original local weak-gradient bounds. Neither a transformed bound nor a
pointwise Lp readout is supplied. Codex AI; attributed native
weak chain/reflection and genuine measure-preserving AE transport reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeOddNormalShearH10_local_gradient_bound
    (v z : EuclideanSpace ℝ (Fin m)) (R B0 : ℝ) (hR : 0 < R) (hB0 : 0 ≤ B0)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (hBound : ∀ j : Fin (m+1),
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) R →
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x‖ ≤ B0) :
    ∀ i : Fin (m+1),∀ᵐ x ∂volume,
      x∈ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v) →
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (nativeOddH10 (nativeNormalShearH10 v U)) x‖ ≤
            ((m+1 : ℕ) : ℝ)*nativeNormalShearRadiusFactor v*B0 := by
  let V := nativeNormalShearH10 v U
  have hs := nativeNormalShearH1_local_gradient_bound v z R B0 hR hB0
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) hBound
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hP : joinTangentialNormal (z,(0 : ℝ))∈HalfSpace.boundary (m+1) := by
    change joinTangentialNormal (z,(0 : ℝ)) (PDE.Common.lastIndex (n := m+1))=0
    simp only [hlast,joinTangentialNormal_last]
  intro i
  have hc : wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeOddH10 V)=
      nativeParityExtend (decide (i=PDE.Common.lastIndex (n := m+1)))
        (wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) := by
    rw [nativeOddH10_coordinate]
    by_cases hi : i=PDE.Common.lastIndex (n := m+1) <;> simp [nativeParityExtend,hi]
  have hV : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v) →
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x‖ ≤
            ((m+1 : ℕ) : ℝ)*nativeNormalShearRadiusFactor v*B0 := by
    simpa only [V,nativeNormalShearH10_coe] using hs i
  have hb := nativeParityExtend_local_norm_bound
    (decide (i=PDE.Common.lastIndex (n := m+1)))
    (wkpCoordinateCLM (singleDerivIndex (m+1) i)
      (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))))
    (joinTangentialNormal (z,(0 : ℝ))) hP
    (R/nativeNormalShearRadiusFactor v)
    (((m+1 : ℕ) : ℝ)*nativeNormalShearRadiusFactor v*B0) hV
  simpa only [hc,V] using hb

end WeightedCalderon.CriticalRegularity
end
