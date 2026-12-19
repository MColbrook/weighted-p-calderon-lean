module
public import ActualOddLocalTestReflection
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.Restriction
import Mathlib.Tactic

/-! Genuine local flux equations extend from actual smooth supported tests to
EVERY zero-boundary H1 test on the open set. The flux is actually restricted
from its whole-space L2 class. Test derivatives are proved zero off their real
support before changing integration domains; the true closed Sobolev core then
gives all tests. No density/zero-extension/all-test certificate is supplied.
Adapted from the attributed actual project reflected-all-test proof and pinned
PDEAtlas zero-trace density; Mathlib support and Hilbert calculus reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_test_lineDeriv_zero_off_tsupport {n : ℕ}
    (φ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ tsupport φ.toFun) :
    (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
      (EuclideanSpace.single i (1 : ℝ)) φ) x = 0 := by
  have hd : fderiv ℝ φ.toFun x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hx ((tsupport_fderiv_subset ℝ) h))
  rw [_root_.TestFunction.lineDerivCLM_apply_of_le (by simp)]
  change lineDeriv ℝ φ.toFun x (EuclideanSpace.single i 1) = 0
  have hdiff : DifferentiableAt ℝ φ.toFun x :=
    φ.contDiff.contDiffAt.differentiableAt (by simp)
  rw [hdiff.lineDeriv_eq_fderiv,hd]
  rfl

theorem actual_flux_all_H10_on_open_of_local_test_integrals {n : ℕ}
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (Q : Fin n → DerivLp n 2 (Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (hQ : ∀ φ : TestFunctionOn n O,
      (∑ i, ∫ x,Q i x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) φ.1) x
            ∂domainMeasure n Set.univ) = 0) :
    ∀ V : H10SpaceOn n O,
      ∑ i, ⟪restrictDerivLp (Set.subset_univ O) (Q i),derivCoordCLM i V⟫_ℝ = 0 := by
  let L : WkpSpaceOn n 1 2 O → ℝ := fun U =>
    ∑ i, ⟪restrictDerivLp (Set.subset_univ O) (Q i),
      wkpCoordinateCLM (singleDerivIndex n i) U⟫_ℝ
  have hL : Continuous L := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.inner (wkpCoordinateCLM (singleDerivIndex n i)).continuous
  have hClosed : IsClosed {U | L U = 0} := isClosed_eq hL continuous_const
  have hTest : ∀ φ : TestFunctionOn n O,
      L (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ) = 0 := by
    intro φ
    have hPair : L (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) φ) =
        ∑ i, ∫ x,Q i x *
          (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
            (EuclideanSpace.single i (1 : ℝ)) φ.1) x
              ∂domainMeasure n O := by
      apply Finset.sum_congr rfl
      intro i _
      have hd := testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal))
        φ (singleDerivIndex n i)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hd,restrictDerivLp_apply_ae (Set.subset_univ O) (Q i)]
        with x hx hq
      rw [Real.inner_apply,hq,_root_.TestFunction.lineDerivCLM_apply_of_le (by simp)]
      have hdif : DifferentiableAt ℝ φ.1.toFun x :=
        φ.1.contDiff.contDiffAt.differentiableAt (by simp)
      change _ = Q i x * lineDeriv ℝ φ.1.toFun x (EuclideanSpace.single i (1 : ℝ))
      rw [hdif.lineDeriv_eq_fderiv]
      apply congrArg (fun a : ℝ => Q i x * a)
      simpa only [wkpCoordinateCLM_apply,singleDerivIndex_toList,PDE.iteratedPartialDeriv,
        PDE.FDeriv.partialDerivative_eq,PDE.partialDeriv] using hx
    have hDomain : (∑ i, ∫ x,Q i x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) φ.1) x
            ∂domainMeasure n O) =
        ∑ i, ∫ x,Q i x *
          (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
            (EuclideanSpace.single i (1 : ℝ)) φ.1) x
              ∂domainMeasure n Set.univ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [domainMeasure,Measure.restrict_univ]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [actual_test_lineDeriv_zero_off_tsupport φ.1 i x
        (fun hs => hx (φ.2 hs)),mul_zero]
    exact hPair.trans (hDomain.trans (hQ φ))
  intro V
  have hv := Wkp0SpaceOn.closed_property_of_testFunctions hClosed hTest V
  change L (V : WkpSpaceOn n 1 2 O) = 0 at hv
  simpa only [L,derivCoordCLM_apply,wkpCoordinateCLM_apply] using hv

theorem actual_reflected_flux_local_all_H10_ball
    {m : ℕ} [Fact (0 < m+1)]
    (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P ∈ HalfSpace.boundary (m+1))
    (R : ℝ) (Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hQ : ∀ ψ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤,
      tsupport ψ.toFun ⊆ ball P R →
      (∀ x ∈ HalfSpace.boundary (m+1),ψ.toFun x = 0) →
      (∑ i, ∫ x,Q i x *
        (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
          (EuclideanSpace.single i (1 : ℝ)) ψ) x
            ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) = 0) :
    ∀ V : H10SpaceOn (m+1) (ball P R),
      ∑ i, ⟪restrictDerivLp (Set.subset_univ (ball P R))
        (nativeOddFluxReflection Q i),derivCoordCLM i V⟫_ℝ = 0 := by
  apply actual_flux_all_H10_on_open_of_local_test_integrals (ball P R) isOpen_ball
  intro φ
  exact actual_reflected_flux_local_distribution_identity P hP R Q hQ φ.1 φ.2

end WeightedCalderon.CriticalRegularity
