module
public import PDE.Spaces.Sobolev.Calculus.Composition.Lipschitz
public import PDE.Spaces.Sobolev.Approximation.ZeroTrace.HalfSpace
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero

/-! True Lipschitz composition preserves the actual halfspace zero trace.
The global zero extension is composed by a genuine Lipschitz map fixing
zero. Its actual global Sobolev graph still vanishes below the plane;
the proved interior approximation theorem then gives the genuine W0
closure on the halfspace. Neither finite measure nor a continuous unknown
or a boundary trace certificate is required. All weak rows retain the
actual one-dimensional derivative coefficient of the scalar map.
Reuse: PDEAtlas Team Apache-2.0 global ACL chain rule and actual halfspace
zero-extension approximation, immutable 5667695a5658fd715b2b0066e961f33fe056b258.
New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter Function
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [Fact (0 < n)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem restrict_lipschitz_zeroExtend_mem_halfspace_Wkp0
    (hp : p ≠ ∞) {F : ℝ → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F) (hF0 : F 0=0)
    (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) :
    restrictCLM (HalfSpace.measurableSet_upper n) (subset_univ (HalfSpace.upper n))
      (lipschitzComposition hF hF0 (zeroExtendWkp0 (HalfSpace.measurableSet_upper n) u)) ∈
        (wkp0SubmoduleOn (n := n) (k := 1) (p := p) (Ω := HalfSpace.upper n)).toSubmodule := by
  let W := zeroExtendWkp0 (HalfSpace.measurableSet_upper n) u
  let S := lipschitzComposition hF hF0 W
  apply HalfSpace.restrict_mem_Wkp0_of_zero_below hp S
  have hcomp : (wkpCoordinateCLM (baseIndex n 1) S : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] F ∘ (wkpCoordinateCLM (baseIndex n 1) W : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simpa only [domainMeasure,Measure.restrict_univ,wkpCoordinateCLM_apply] using
      lipschitzComposition_base_ae hF hF0 W
  have hzero := zeroExtendWkp0_coordinate_ae_eq_zero (HalfSpace.measurableSet_upper n) u (baseIndex n 1)
  filter_upwards [hcomp,hzero] with x hc hz hlast
  change (wkpCoordinateCLM (baseIndex n 1) S) x=0
  exact hc.trans (by
    rw [Function.comp_apply,hz (fun hin => not_lt_of_ge hlast hin),hF0])

def halfspaceLipschitzWkp0 (hp : p ≠ ∞) {F : ℝ → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) (hF0 : F 0=0)
    (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) : Wkp0SpaceOn n 1 p (HalfSpace.upper n) :=
  ⟨restrictCLM (HalfSpace.measurableSet_upper n) (subset_univ (HalfSpace.upper n))
    (lipschitzComposition hF hF0 (zeroExtendWkp0 (HalfSpace.measurableSet_upper n) u)),
      restrict_lipschitz_zeroExtend_mem_halfspace_Wkp0 hp hF hF0 u⟩

theorem halfspaceLipschitzWkp0_base_ae (hp : p ≠ ∞) {F : ℝ → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) (hF0 : F 0=0) (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) :
    (wkpCoordinateCLM (baseIndex n 1) (halfspaceLipschitzWkp0 hp hF hF0 u : WkpSpaceOn n 1 p (HalfSpace.upper n)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => F (wkpCoordinateCLM (baseIndex n 1) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x) := by
  let W := zeroExtendWkp0 (HalfSpace.measurableSet_upper n) u
  let S := lipschitzComposition hF hF0 W
  have hglobal := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper n)))
    (lipschitzComposition_base_ae hF hF0 W)
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper n) (subset_univ (HalfSpace.upper n)) S (baseIndex n 1),
    hglobal,zeroExtendWkp0_coordinate_ae_on (HalfSpace.measurableSet_upper n) u (baseIndex n 1)] with x hx hy hz
  exact hx.trans (hy.trans (congrArg F hz))

theorem halfspaceLipschitzWkp0_derivative_ae (hp : p ≠ ∞) {F : ℝ → ℝ} {C : ℝ≥0}
    (hF : LipschitzWith C F) (hF0 : F 0=0) (u : Wkp0SpaceOn n 1 p (HalfSpace.upper n)) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (halfspaceLipschitzWkp0 hp hF hF0 u : WkpSpaceOn n 1 p (HalfSpace.upper n)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (HalfSpace.upper n)]
        fun x => deriv F (wkpCoordinateCLM (baseIndex n 1) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x)*
          wkpCoordinateCLM (singleDerivIndex n i) (u : WkpSpaceOn n 1 p (HalfSpace.upper n)) x := by
  let W := zeroExtendWkp0 (HalfSpace.measurableSet_upper n) u
  let S := lipschitzComposition hF hF0 W
  have hglobal := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper n)))
    (lipschitzComposition_derivative_ae hF hF0 W i)
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper n) (subset_univ (HalfSpace.upper n)) S (singleDerivIndex n i),
    hglobal,zeroExtendWkp0_coordinate_ae_on (HalfSpace.measurableSet_upper n) u (baseIndex n 1),
    zeroExtendWkp0_coordinate_ae_on (HalfSpace.measurableSet_upper n) u (singleDerivIndex n i)] with x hx hy hb hd
  exact hx.trans (hy.trans (congrArg₂ (fun s t : ℝ => deriv F s*t) hb hd))

end WeightedCalderon.Extension
