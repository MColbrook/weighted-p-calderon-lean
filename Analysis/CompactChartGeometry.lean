module

public import PDE.Elliptic.Regularity.Boundary.ChartCoefficientRegularity

/-! Genuine compact chart geometry constants before ALL coefficients/states.
Actual compact minima of the inverse Jacobian and compact operator-norm
bounds of both derivatives construct a positive determinant floor and
positive lower singular-value bound on ANY compact subset of a genuine
chart target. No numerical geometry constant is supplied. This extends
PDEAtlas Team's Apache-2.0 exists_inverseChartJacobianWeight_lowerBound_on_cutoff
and exists_gradientLowerBound_on_cutoff compact arguments to arbitrary
compact targets; it REUSES the actual public inverse-derivative lower-bound
and local Jacobian-positivity proofs, without a C2 atlas certificate.
New assembly Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_compact_chart_geometry {n : ℕ} [Fact (0 < n)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hInv : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKt : K ⊆ E.target) :
    ∃ J0 J1 D0 μ : ℝ,0 < J0 ∧ 0 < J1 ∧ 0 < D0 ∧ 0 < μ ∧
      ∀ y ∈ K,J0 ≤ inverseChartJacobianWeight E y ∧ inverseChartJacobianWeight E y ≤ J1 ∧
        ‖fderiv ℝ (fun x => E x) (E.symm y)‖≤D0 ∧
        HasGradientLowerBound (chartDerivativeMatrix E (E.symm y)) μ := by
  have hJ : Continuous (inverseChartJacobianWeight E) :=
    (ContinuousLinearMap.continuous_det.comp (hInv.continuous_fderiv (by norm_num))).abs
  have hF : Continuous (fun y => fderiv ℝ (fun x => E x) (E.symm y)) :=
    (hE.continuous_fderiv (by norm_num)).comp hInv.continuous
  have hI : Continuous (fun y => fderiv ℝ (fun z => E.symm z) y) :=
    hInv.continuous_fderiv (by norm_num)
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos,fun y hy =>
      (Set.eq_empty_iff_forall_notMem.1 hEmpty y hy).elim⟩
  obtain ⟨y0,hy0,hmin⟩ := hK.exists_isMinOn hNonempty hJ.continuousOn
  obtain ⟨BJ,hBJ⟩ := hK.exists_bound_of_continuousOn hJ.continuousOn
  obtain ⟨BF,hBF⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨BI,hBI⟩ := hK.exists_bound_of_continuousOn hI.continuousOn
  have hBIpos : 0 < max BI 1 := lt_max_of_lt_right one_pos
  refine ⟨inverseChartJacobianWeight E y0,max BJ 1,max BF 1,(max BI 1)⁻¹,
    inverseChartJacobianWeight_pos_on_target E hE hInv (hKt hy0),
    lt_max_of_lt_right one_pos,lt_max_of_lt_right one_pos,inv_pos.mpr hBIpos,?_⟩
  intro y hy
  refine ⟨hmin hy,?_,(hBF y hy).trans (le_max_left BF 1),?_⟩
  · have hself : inverseChartJacobianWeight E y≤‖inverseChartJacobianWeight E y‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (inverseChartJacobianWeight E y)
    exact hself.trans ((hBJ y hy).trans (le_max_left BJ 1))
  · exact hasGradientLowerBound_of_inverseDerivative_norm_le E hE hInv (hKt hy) hBIpos
      ((hBI y hy).trans (le_max_left BI 1))

end WeightedCalderon.CriticalRegularity
