module

public import NativeSuperlevelHeight

/-!
# Actual native upper-truncation derivative with the literal level set

The true positive part of u-k is an actual H1 state. Its genuine weak
coordinate derivative equals that of u on k<u and vanishes elsewhere,
with the actual zero derivative of the native constant accounted for.
This exposes the precise native identity used in level-strip estimates.
Author: Codex AI; reuse pinned native positive-part
composition and genuine constant weak derivatives.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

def nativeUpperTruncation {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) : WkpSpaceOn n 1 2 V :=
  lipschitzCompositionOn hV.isOpen Lp.lipschitzWith_pos_part (u-wkpConstant k)

theorem nativeUpperTruncation_base_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (wkpBaseCoordinateCLM (nativeUpperTruncation u k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => max (wkpBaseCoordinateCLM u x-k) 0 := native_superlevel_base_ae u k

theorem nativeUpperTruncation_derivative_ae {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) (i : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n i) (nativeUpperTruncation u k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => if k < wkpBaseCoordinateCLM u x then
        wkpCoordinateCLM (singleDerivIndex n i) u x else 0 := by
  have hd : (wkpCoordinateCLM (singleDerivIndex n i) (u-wkpConstant k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] wkpCoordinateCLM (singleDerivIndex n i) u := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex n i) u)
        (wkpCoordinateCLM (singleDerivIndex n i) (wkpConstant k)),
      wkpConstant_deriv_ae (n := n) (p := 2) (Ω := V) k i] with x hx hconst
    exact hx.trans ((congrArg (wkpCoordinateCLM (singleDerivIndex n i) u x - ·) hconst).trans (sub_zero _))
  have hbase : (wkpBaseCoordinateCLM (u-wkpConstant k) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n V] fun x => wkpBaseCoordinateCLM u x-k := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (wkpBaseCoordinateCLM u) (wkpBaseCoordinateCLM (wkpConstant k)),
      wkpConstant_base_ae (n := n) (p := 2) (Ω := V) k] with x hx hconst
    exact hx.trans (congrArg (wkpBaseCoordinateCLM u x - ·) hconst)
  filter_upwards [lipschitzCompositionOn_posPart_derivative_ae (u-wkpConstant k) i,hbase,hd]
    with x hx hb hdv
  change wkpCoordinateCLM (singleDerivIndex n i) (nativeUpperTruncation u k) x =
    (if 0 < wkpBaseCoordinateCLM (u-wkpConstant k) x then
      wkpCoordinateCLM (singleDerivIndex n i) (u-wkpConstant k) x else 0) at hx
  rw [hx,hb,hdv]
  simp only [sub_pos]


end WeightedCalderon.CriticalRegularity
