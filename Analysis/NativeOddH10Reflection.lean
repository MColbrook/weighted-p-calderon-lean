module
public import NativeEvenReflectionCalculus
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero
import Mathlib.Tactic

/-! Genuine odd H1 reflection from the actual zero-trace space.
The construction is TWO times the actual H1 zero extension minus the actual
even H1 extension. Its true weak first rows have the opposite parity.
Reuse: pinned PDEAtlas Team Apache-2.0 zero extension/even reflection and Lp
identities, and the attributed native reflection calculus. Codex AI.
This file constructs functions and derivatives; it does not assert a PDE. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.ZeroTrace
open scoped ENNReal Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

def nativeOddH10 {n : ℕ} [Fact (0 < n)]
    (U : Wkp0SpaceOn n 1 2 (HalfSpace.upper n)) :
    WkpSpaceOn n 1 2 (univ : Set (EuclideanSpace ℝ (Fin n))) :=
  (2 : ℝ) • zeroExtendWkp0 (HalfSpace.measurableSet_upper n) U -
    nativeEvenH1 (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))

theorem nativeOddH10_base {n : ℕ} [Fact (0 < n)]
    (U : Wkp0SpaceOn n 1 2 (HalfSpace.upper n)) :
    wkpBaseCoordinateCLM (nativeOddH10 U) =
      HalfSpace.oddExtendLp (n := n) (p := 2)
        (wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) := by
  simp only [nativeOddH10, map_sub, map_smul]
  have hz := zeroExtendWkp0_coordinate (HalfSpace.measurableSet_upper n) U
    (baseIndex n 1)
  change wkpBaseCoordinateCLM (zeroExtendWkp0 _ U) = _ at hz
  rw [hz, nativeEvenH1_base]
  dsimp [HalfSpace.evenExtendLp, HalfSpace.oddExtendLp, HalfSpace.embedUpper]
  simp only [add_apply, sub_apply]
  module

theorem nativeOddH10_coordinate {n : ℕ} [Fact (0 < n)]
    (U : Wkp0SpaceOn n 1 2 (HalfSpace.upper n)) (i : Fin n) :
    wkpCoordinateCLM (singleDerivIndex n i) (nativeOddH10 U) =
      if i = PDE.Common.lastIndex (n := n) then
        HalfSpace.evenExtendLp (n := n) (p := 2)
          (wkpCoordinateCLM (singleDerivIndex n i) (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)))
      else HalfSpace.oddExtendLp (n := n) (p := 2)
        (wkpCoordinateCLM (singleDerivIndex n i) (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) := by
  simp only [nativeOddH10, map_sub, map_smul]
  rw [zeroExtendWkp0_coordinate, nativeEvenH1_coordinate]
  by_cases hi : i = PDE.Common.lastIndex (n := n)
  · simp only [hi, ite_true]
    dsimp [HalfSpace.evenExtendLp, HalfSpace.oddExtendLp, HalfSpace.embedUpper]
    simp only [add_apply, sub_apply]
    module
  · simp only [hi, ite_false]
    dsimp [HalfSpace.evenExtendLp, HalfSpace.oddExtendLp, HalfSpace.embedUpper]
    simp only [add_apply, sub_apply]
    module

theorem nativeOddH10_base_piecewise_ae {n : ℕ} [Fact (0 < n)]
    (U : Wkp0SpaceOn n 1 2 (HalfSpace.upper n)) :
    (wkpBaseCoordinateCLM (nativeOddH10 U) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] fun x => if x ∈ HalfSpace.upper n then
        wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n)) x
      else -wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))
        (HalfSpace.reflect n x) := by
  rw [nativeOddH10_base]
  exact (HalfSpace.oddExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := 2)
    (wkpBaseCoordinateCLM (U : WkpSpaceOn n 1 2 (HalfSpace.upper n))) _
    Filter.EventuallyEq.rfl).trans (native_halfspace_piecewise_swap_ae _ _)

end WeightedCalderon.CriticalRegularity
