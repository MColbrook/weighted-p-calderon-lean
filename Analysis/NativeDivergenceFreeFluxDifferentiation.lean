module
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Linearization
public import PDE.Elliptic.Variational.ShiftedDivergenceForm
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Rescaling.Testing
import Mathlib.Tactic

/-! Actual differentiation of a divergence-free H1 FLUX, retaining divergence
forcing rather than rewriting it as a Hessian-log scalar load. Every derivative
of the SAME actual flux is divergence-free against EVERY native H10 test.
Weak integration by parts, commuting derivatives of genuine smooth tests and
actual compact-test density prove the equation. No differentiated PDE premise.
Attributed adaptation of PDEAtlas Linearization.coordinateDerivative_flux_test
(Apache-2.0, pinned source); Codex AI new public all-H10 zero-load assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE PDE.Analysis
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem native_divergence_free_H1_flux_derivative_compact_test
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (hWeak : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ) = 0)
    (k : Fin n) (φ : TestFunctionOn n Ω) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),
      derivCoordCLM i (testFunctionToH10 φ)⟫_ℝ) = 0 := by
  let ψ := φ.iteratedPartialDeriv [k]
  have hψ : ψ.1.toFun = ∂[k] φ.1.toFun := rfl
  have hTest := hWeak (testFunctionToH10 ψ)
  simp only [inner_deriv_testFunction_data_eq_integral] at hTest ⊢
  have hFluxTest (i : Fin n) :
      (∫ x,wkpBaseCoordinateCLM (Q i) x*(∂[i] ψ.1.toFun) x
        ∂domainMeasure n Ω) =
      -(∫ x,wkpCoordinateCLM (singleDerivIndex n k) (Q i) x*
        (∂[i] φ.1.toFun) x ∂domainMeasure n Ω) := by
    have hQi : HasWeakDerivativeOn Ω [k]
        (wkpBaseCoordinateCLM (Q i))
        (wkpCoordinateCLM (singleDerivIndex n k) (Q i)) := by
      simpa only [firstDerivIndex_one,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
        (Q i).property.hasWeakDerivativeOn_first (by norm_num) k
    have hComm :
        ∂[i] ψ.1.toFun =
          iteratedPartialDeriv [k] (φ.iteratedPartialDeriv [i]).1.toFun := by
      rw [hψ,TestFunctionOn.iteratedPartialDeriv_toFun]
      simpa only [iteratedPartialDeriv,TestFunction.toFun_eq_coe] using
        iteratedPartialDeriv_congr_perm_smooth φ.1.contDiff (List.Perm.swap k i [])
    rw [hComm]
    simpa only [TestFunctionOn.iteratedPartialDeriv_toFun,iteratedPartialDeriv,
      List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul] using
      hQi (φ.iteratedPartialDeriv [i]).1 (φ.iteratedPartialDeriv [i]).2
  simp_rw [hFluxTest] at hTest
  exact neg_eq_zero.mp (by simpa only [Finset.sum_neg_distrib] using hTest)

theorem native_divergence_free_H1_flux_derivative_all_tests
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω)
    (hWeak : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ) = 0) :
    ∀ (k : Fin n) (v : H10SpaceOn n Ω),
      (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),
        derivCoordCLM i v⟫_ℝ) = 0 := by
  intro k
  let f := fun v : H10SpaceOn n Ω =>
    ∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),derivCoordCLM i v⟫_ℝ
  have hf : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.inner (derivCoordCLM i).continuous
  have hEq : f ∘ testFunctionToH10Linear =
      (fun _ : H10SpaceOn n Ω => (0 : ℝ)) ∘ testFunctionToH10Linear := by
    funext φ
    exact native_divergence_free_H1_flux_derivative_compact_test Q hWeak k φ
  exact fun v => congrFun
    (denseRange_testFunctionToH10Linear.equalizer hf continuous_const hEq) v

end WeightedCalderon.CriticalRegularity
