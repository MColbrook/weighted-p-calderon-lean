module
public import CoordinateIndependentWeakDerivative
import Mathlib.Tactic

/-! The actual parity-reflected constant flux is divergence-free against every
genuine H10 test on a finite measurable domain. Tangential components are
bounded normal sign fields with zero TANGENTIAL weak derivative; the normal
component is constant. No full H1 regularity of a jump field is asserted.
The L2 baseline itself is constructed, so it can be subtracted on a bounded
ball without treating a global constant as L2 on the infinite halfspace.
PDEAtlas ACL/weak integration and Mathlib Lp proofs reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Slices
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeOddNormalConstant {m : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
  if 0 < x (Fin.last m) then c else -c

theorem nativeOddNormalConstant_measurable {m : ℕ} (c : ℝ) :
    Measurable (nativeOddNormalConstant (m := m) c) := by
  apply Measurable.ite
  · exact (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last m)).continuous).measurableSet
  · exact measurable_const
  · exact measurable_const

theorem nativeOddNormalConstant_norm {m : ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m+1))) :
    ‖nativeOddNormalConstant c x‖ ≤ |c| := by
  dsimp only [nativeOddNormalConstant]
  split_ifs <;> simp [Real.norm_eq_abs]

theorem nativeOddNormalConstant_locallyIntegrable {m : ℕ} (c : ℝ) :
    LocallyIntegrableOn (nativeOddNormalConstant (m := m) c) Set.univ volume := by
  have hm : MemLp (nativeOddNormalConstant (m := m) c) ∞
      (domainMeasure (m+1) Set.univ) :=
    memLp_top_of_bound (nativeOddNormalConstant_measurable c).aestronglyMeasurable |c|
      (Filter.Eventually.of_forall (nativeOddNormalConstant_norm c))
  exact memLp_locallyIntegrableOn_domain hm (by simp)

theorem nativeOddNormalConstant_coordinate_independent {m : ℕ}
    (c : ℝ) (i : Fin (m+1)) (hi : i ≠ Fin.last m)
    (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    nativeOddNormalConstant c (joinCoordinate i (y,t)) =
      nativeOddNormalConstant c (joinCoordinate i (y,0)) := by
  have hh : joinCoordinate i (y,t) (Fin.last m) =
      joinCoordinate i (y,0) (Fin.last m) := by
    rcases i.eq_self_or_eq_succAbove (Fin.last m) with h | ⟨j,h⟩
    · exact (hi h.symm).elim
    · rw [h]
      simp only [joinCoordinate_apply_succAbove]
  simp only [nativeOddNormalConstant,hh]

def nativeParityConstantField {m : ℕ} (c : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (x : EuclideanSpace ℝ (Fin (m+1))) : ℝ :=
  if i = Fin.last m then c i else nativeOddNormalConstant (c i) x

theorem nativeParityConstantField_measurable {m : ℕ}
    (c : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    Measurable (nativeParityConstantField c i) := by
  change Measurable (fun x : EuclideanSpace ℝ (Fin (m+1)) =>
    if i = Fin.last m then c i else nativeOddNormalConstant (c i) x)
  by_cases hi : i = Fin.last m
  · simpa only [nativeParityConstantField,hi,ite_true] using
      (measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin (m+1)) => c i))
  · simpa only [nativeParityConstantField,hi,ite_false] using
      nativeOddNormalConstant_measurable (m := m) (c i)

theorem nativeParityConstantField_norm {m : ℕ}
    (c : Fin (m+1) → ℝ) (i : Fin (m+1))
    (x : EuclideanSpace ℝ (Fin (m+1))) :
    ‖nativeParityConstantField c i x‖ ≤ |c i| := by
  by_cases hi : i = Fin.last m
  · simp only [nativeParityConstantField,hi,ite_true,Real.norm_eq_abs]
    exact le_rfl
  · simpa only [nativeParityConstantField,hi,ite_false] using
      nativeOddNormalConstant_norm (c i) x

def nativeReflectedConstantFlux {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1))))
    [IsFiniteMeasure (domainMeasure (m+1) O)] (c : Fin (m+1) → ℝ)
    (i : Fin (m+1)) : DerivLp (m+1) 2 O :=
  (MemLp.of_bound (nativeParityConstantField_measurable c i).aestronglyMeasurable
    |c i| (Filter.Eventually.of_forall (nativeParityConstantField_norm c i))).toLp _

theorem nativeReflectedConstantFlux_ae {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1))))
    [IsFiniteMeasure (domainMeasure (m+1) O)] (c : Fin (m+1) → ℝ)
    (i : Fin (m+1)) :
    (nativeReflectedConstantFlux O c i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) O] nativeParityConstantField c i :=
  MemLp.coeFn_toLp _

theorem nativeReflectedConstantFlux_pair_zero {m : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O)
    [IsFiniteMeasure (domainMeasure (m+1) O)] (c : Fin (m+1) → ℝ)
    (i : Fin (m+1)) (V : H10SpaceOn (m+1) O) :
    ⟪nativeReflectedConstantFlux O c i,derivCoordCLM i V⟫_ℝ = 0 := by
  by_cases hi : i = Fin.last m
  · apply inner_constant_derivCoordCLM_eq_zero (c i)
    have he : nativeParityConstantField c i = (fun _ => c i) := by
      funext x
      simp only [nativeParityConstantField,hi,ite_true]
    simpa only [he] using nativeReflectedConstantFlux_ae O c i
  · apply inner_coordinate_independent_derivCoordCLM_eq_zero O hO i
      (nativeOddNormalConstant (c i)) (nativeOddNormalConstant_locallyIntegrable (c i))
      (nativeOddNormalConstant_coordinate_independent (c i) i hi)
    have he : nativeParityConstantField c i = nativeOddNormalConstant (c i) := by
      funext x
      simp only [nativeParityConstantField,hi,ite_false]
    simpa only [he] using nativeReflectedConstantFlux_ae O c i

end WeightedCalderon.CriticalRegularity
