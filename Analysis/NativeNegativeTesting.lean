module

public import NativeNegativeStrip
public import NativeEquationScaling
public import NativeSingleTestEnergy

/-!
# Actual negative-part squared-cutoff equation and restricted forcing

The true native equation constructs the actual equation of k-u with load
-f. Its actual positive-part test is the genuine negative truncation of
u. The true L2 load is then restricted to the actual set u<k, because the
native test vanishes elsewhere. No negative-part PDE against arbitrary
tests is asserted. This is the literal single equation needed by the
symmetric-positive metric energy argument.
Author: Codex AI; reuse the independently reviewed
native affine equation scaling and pinned PDEAtlas positive-part testing.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem native_wkpConstant_zero {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V] :
    wkpConstant (n := n) (p := 2) (Ω := V) (0 : ℝ)=0 := by
  apply wkpBaseCoordinateCLM_injective hV.isOpen
  rw [map_zero]
  apply Lp.ext
  exact (wkpConstant_base_ae (n := n) (p := 2) (Ω := V) 0).trans
    (Lp.coeFn_zero ℝ 2 (domainMeasure n V)).symm

theorem native_weak_equation_constant_sub {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (A : Fin n → Fin n → DerivLp n ∞ V) (f : DerivLp n 2 V)
    (u : WkpSpaceOn n 1 2 V) (hu : IsInteriorWeakDivergenceSolution A f u) (k : ℝ) :
    IsInteriorWeakDivergenceSolution A (-f) (wkpConstant k-u) := by
  have hh := native_weak_equation_affine_normalization A f u hu 1 (-1) k
  simpa only [one_smul,one_mul,neg_one_smul,neg_sub] using hh

theorem native_negative_part_actual_single_equation {n : ℕ} [Fact (0 < n)]
    {V : Set (EuclideanSpace ℝ (Fin n))} [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
    (A : Fin n → Fin n → DerivLp n ∞ V) (f : DerivLp n 2 V)
    (u : WkpSpaceOn n 1 2 V) (hu : IsInteriorWeakDivergenceSolution A f u) (k : ℝ)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V) :
    ∃ g : DerivLp n 2 V,
      (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        (fun x => if wkpBaseCoordinateCLM u x < k then -f x else 0) ∧
      interiorVariableCoeffForm (multiplicationCoefficientOperator A) (nativeLowerTruncation u k)
        (cutoffH1ToH10 hV.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη)
          (nativeLowerTruncation u k)) =
      loadFunctional g
        (cutoffH1ToH10 hV.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη)
          (nativeLowerTruncation u k)) := by
  classical
  let E := {x | wkpBaseCoordinateCLM u x < k}
  have hE : MeasurableSet E := measurableSet_lt (Lp.stronglyMeasurable _).measurable measurable_const
  let g : DerivLp n 2 V := (((Lp.memLp f).neg).indicator hE.nullMeasurableSet).toLp _
  have hg : (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
      fun x => if wkpBaseCoordinateCLM u x < k then -f x else 0 := MemLp.coeFn_toLp _
  refine ⟨g,hg,?_⟩
  let T := nativeLowerTruncation u k
  let v := cutoffH1ToH10 hV.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη) T
  have hh := IsInteriorWeakDivergenceSolution.superlevel_cutoff_equation
    A (-f) (wkpConstant k-u) (native_weak_equation_constant_sub A f u hu k) 0
    (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη)
  simp only [native_wkpConstant_zero,sub_zero] at hh
  change interiorVariableCoeffForm (multiplicationCoefficientOperator A) T v=loadFunctional (-f) v at hh
  have hload : loadFunctional (-f) v=loadFunctional g v := by
    rw [loadFunctional_apply,loadFunctional_apply,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    have hvrep : (baseCoordCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => (squaredCutoff η).toFun x*wkpBaseCoordinateCLM T x :=
      cutoffCLM_base_apply_ae (squaredCutoff η) T
    filter_upwards [hg,Lp.coeFn_neg f,hvrep,nativeLowerTruncation_base_ae u k] with x hx hfx hvx htx
    change (-f : DerivLp n 2 V) x = -f x at hfx
    by_cases h : wkpBaseCoordinateCLM u x < k
    · rw [hx,if_pos h,hfx]
    · have ht0 : wkpBaseCoordinateCLM T x=0 := by
        rw [htx,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      simp only [hvx,ht0,mul_zero,inner_zero_right]
  exact hh.trans hload


end WeightedCalderon.CriticalRegularity
