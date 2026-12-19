module
public import PDE.Spaces.Sobolev.Calculus.Slicing.ACLConverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! A literal coordinate primitive of a continuous scalar source. The selected
weak derivative is derived from the actual one-dimensional FTC and the pinned
PDEAtlas coordinate-line ACL converse; tangential derivatives of the source
are never assumed. Mathlib integral continuity/FTC (Yury Kudryashov et al.)
and PDEAtlas Team Apache-2.0 coordinate/ACL proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.Slices
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

def actualCoordinatePrimitive (i : Fin (m+1)) (f : E→ℝ) (x : E) : ℝ :=
  ∫ s in (0:ℝ)..(splitCoordinate i x).2,coordinateSlice i f (splitCoordinate i x).1 s

theorem actualCoordinatePrimitive_slice (i : Fin (m+1)) (f : E→ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    coordinateSlice i (actualCoordinatePrimitive i f) y t=
      ∫ s in (0:ℝ)..t,coordinateSlice i f y s := by
  simp only [coordinateSlice,actualCoordinatePrimitive,split_joinCoordinate]

theorem actualCoordinatePrimitive_unit_formula (i : Fin (m+1)) (f : E→ℝ) (x : E) :
    actualCoordinatePrimitive i f x=(splitCoordinate i x).2*
      ∫ s in (0:ℝ)..1,
        coordinateSlice i f (splitCoordinate i x).1 (s*(splitCoordinate i x).2) := by
  simpa only [actualCoordinatePrimitive,zero_mul,one_mul,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_right
      (coordinateSlice i f (splitCoordinate i x).1)
      (a := (0:ℝ)) (b := (1:ℝ)) (splitCoordinate i x).2).symm

theorem actualCoordinatePrimitive_continuous (i : Fin (m+1)) (f : E→ℝ)
    (hf : Continuous f) : Continuous (actualCoordinatePrimitive i f) := by
  have hSplit : Continuous (splitCoordinate i) := (coordinateContinuousLinearEquiv i).continuous
  have hJoin : Continuous (joinCoordinate i) := (coordinateContinuousLinearEquiv i).symm.continuous
  have hIntegrand : Continuous (fun p : E×ℝ =>
      coordinateSlice i f (splitCoordinate i p.1).1 (p.2*(splitCoordinate i p.1).2)) :=
    hf.comp (hJoin.comp (((hSplit.comp continuous_fst).fst).prodMk
      (continuous_snd.mul ((hSplit.comp continuous_fst).snd))))
  have hInt := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure ℝ)) (s := Icc (0:ℝ) 1)
    (f := fun (x : E) (s : ℝ) => coordinateSlice i f (splitCoordinate i x).1
      (s*(splitCoordinate i x).2)) hIntegrand isCompact_Icc
  have hInt' : Continuous (fun x : E => ∫ s in (0:ℝ)..1,
      coordinateSlice i f (splitCoordinate i x).1 (s*(splitCoordinate i x).2)) := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      integral_Icc_eq_integral_Ioc] using hInt
  have hEq : actualCoordinatePrimitive i f=(fun x : E => (splitCoordinate i x).2*
      ∫ s in (0:ℝ)..1,
        coordinateSlice i f (splitCoordinate i x).1 (s*(splitCoordinate i x).2)) :=
    funext (actualCoordinatePrimitive_unit_formula i f)
  rw [hEq]
  exact hSplit.snd.mul hInt'

theorem actualCoordinatePrimitive_hasWeakDerivative (i : Fin (m+1)) (f : E→ℝ)
    (hf : Continuous f) :
    HasWeakDerivativeOn (n := m+1) univ [i] (actualCoordinatePrimitive i f) f := by
  have hSlice (y : EuclideanSpace ℝ (Fin m)) : Continuous (coordinateSlice i f y) :=
    hf.comp ((coordinateContinuousLinearEquiv i).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  apply hasWeakDerivativeOn_of_locallyIntegrable_ae_coordinate_acl i
    ((actualCoordinatePrimitive_continuous i f hf).continuousOn.locallyIntegrableOn MeasurableSet.univ)
    (hf.continuousOn.locallyIntegrableOn MeasurableSet.univ)
    (r := fun y t => ∫ s in (0:ℝ)..t,coordinateSlice i f y s)
  · filter_upwards with y
    exact Filter.Eventually.of_forall (fun t => (actualCoordinatePrimitive_slice i f y t).symm)
  · filter_upwards with y
    intro a b
    let a0 := min (0:ℝ) (min a b)
    let b0 := max (0:ℝ) (max a b)
    have h0 : (0:ℝ)∈uIcc a0 b0 :=
      Icc_subset_uIcc ⟨min_le_left _ _,le_max_left _ _⟩
    have hAC := ((hSlice y).intervalIntegrable a0 b0).absolutelyContinuousOnInterval_intervalIntegral h0
    apply hAC.mono
    have hab : a0≤b0 := (min_le_left _ _).trans (le_max_left _ _)
    rw [uIcc_of_le hab]
    intro t ht
    exact ⟨(min_le_right _ _).trans ht.1,ht.2.trans (le_max_right _ _)⟩
  · filter_upwards with y
    filter_upwards with t
    exact ((hSlice y).integral_hasStrictDerivAt 0 t).hasDerivAt

end WeightedCalderon.CriticalRegularity
