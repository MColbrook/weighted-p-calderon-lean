module
public import ActualUpperZeroBoundaryTest
public import NativeNormalShearLocalDivergence
public import ActualOddLocalDivergenceReflection
import Mathlib.Tactic

/-! Actual local H10-test equations give the genuine local distributional
equation, then the actual sheared/odd-reflected equation on the smaller full ball.
Test membership, support, scalar and derivative representatives are derived.
No global halfspace PDE or reflected-PDE certificate is assumed.
Reuses the attributed pinned PDEAtlas H10 graph/density and Mathlib L2 proofs
through the checked local reflection and actual shear. Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem actualUpperZeroBoundaryH10Test_support_ae
    (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ)
    (ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (hz : ∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0)
    (hψ : tsupport ψ.toFun ⊆ ball P R) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∉ ball P R →
        wkpBaseCoordinateCLM (actualUpperZeroBoundaryH10Test ψ hz :
          WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0 := by
  filter_upwards [actualUpperZeroBoundaryH10Test_base_ae ψ hz] with x hx
  intro hout
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport (fun ht => hout (hψ ht))

theorem actual_upper_local_divergence_test_identity
    (P : EuclideanSpace ℝ (Fin (m+1))) (R : ℝ)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hU : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∉ ball P R →
          wkpBaseCoordinateCLM
            (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∀ ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤,
      tsupport ψ.toFun ⊆ ball P R →
      (∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) →
      (∑ i, ∫ x,
        ((∑ j, multiplicationCoefficientOperator a i j (derivCoordCLM j U)) - F i) x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) ψ) x
            ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) = 0 := by
  intro ψ hψ hz
  let V := actualUpperZeroBoundaryH10Test ψ hz
  let Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)) :=
    fun i => (∑ j, multiplicationCoefficientOperator a i j (derivCoordCLM j U)) - F i
  have ho := hU V (actualUpperZeroBoundaryH10Test_support_ae P R ψ hz hψ)
  have hPair : (∑ i, ⟪Q i,derivCoordCLM i V⟫_ℝ) = 0 := by
    change (∑ i, ⟪(∑ j,
      multiplicationCoefficientOperator a i j (derivCoordCLM j U)) - F i,
        derivCoordCLM i V⟫_ℝ) = 0
    simp only [inner_sub_left,sum_inner,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ho
  exact (actual_upper_zero_boundary_test_flux_pairing Q ψ hz).symm.trans hPair

theorem actual_sheared_odd_local_divergence_equation
    (v z : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hU : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∉ ball (joinTangentialNormal (z,0)) R →
          wkpBaseCoordinateCLM
            (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∀ V : H10SpaceOn (m+1)
        (ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v)),
      interiorVariableCoeffForm
        (multiplicationCoefficientOperator (fun i j =>
          restrictDerivLp (Set.subset_univ
            (ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v)))
              (nativeOddCoefficientReflection (nativeNormalShearCoefficients v a) i j)))
        (restrictCLM isOpen_ball.measurableSet (Set.subset_univ
          (ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v)))
            (nativeOddH10 (nativeNormalShearH10 v U))) V =
      ∑ i, ⟪restrictDerivLp (Set.subset_univ
        (ball (joinTangentialNormal (z,0)) (R/nativeNormalShearRadiusFactor v)))
          (nativeOddFluxReflection (nativeNormalShearForcing v F) i),derivCoordCLM i V⟫_ℝ := by
  have hlast : PDE.Common.lastIndex (n := m+1) = Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hP : joinTangentialNormal (z,(0 : ℝ)) ∈ HalfSpace.boundary (m+1) := by
    change (joinTangentialNormal (z,(0 : ℝ))) (PDE.Common.lastIndex (n := m+1)) = 0
    rw [hlast,joinTangentialNormal_last]
  exact actual_odd_linear_divergence_reflection_local_ball
    (joinTangentialNormal (z,0)) hP (R/nativeNormalShearRadiusFactor v)
    (nativeNormalShearCoefficients v a) (nativeNormalShearH10 v U)
    (nativeNormalShearForcing v F)
    (actual_upper_local_divergence_test_identity _ _ _ _ _
      (actual_normal_shear_local_divergence_equation v z hR a U F hU))

end WeightedCalderon.CriticalRegularity
