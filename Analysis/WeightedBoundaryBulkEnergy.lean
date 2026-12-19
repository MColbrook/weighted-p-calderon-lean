module
public import NativeH1MatrixEnergy
public import WeightedBoundaryLiftPairing

/-! True equality of the weighted tensor-square-root energy and the
smooth SPD matrix energy for a boundary lift supported in their actual
common collar. Both slots are actual H1 states; only the first needs
collar support. The tensor pairing and native weak-coordinate integral
are proved before using actual coefficient equality. No physical DN or
kernel comparison is supplied as a premise.
New proof assembly: Codex AI. Attributed real
tensor-square-root identity and native matrix integral reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)

 theorem boundedH1WeightedGradient_pairing
    (U V : H¹((D.carrier : Set (Space (m+1))))) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),
      wkpGradientCLM V x⟫_ℝ) (domainMeasure D.carrier) ∧
    ⟪boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U,
      boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound V⟫_ℝ=
      ∫ x,⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),wkpGradientCLM V x⟫_ℝ
        ∂domainMeasure D.carrier := by
  let E := boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
  have hpt : (fun x => ⟪E U x,E V x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),wkpGradientCLM V x⟫_ℝ := by
    filter_upwards [boundedH1WeightedGradient_ae D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U,
      boundedH1WeightedGradient_ae D C N hp hC hN γ a hγm hγnonneg hγC ha haBound V,hγnonneg]
      with x hU hV hγx
    rw [hU,hV,tensorSqrt_inner p (γ x) (by linarith) hγx,
      fluxDerivative_symmetric,real_inner_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (E U) (E V)).congr hpt,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hpt

 theorem compactBoundaryLift_weighted_energy_eq_matrix
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V)
    (W : H¹((D.carrier : Set (Space (m+1))))) :
    ⟪boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound (compactBoundaryLift D φ),
      boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound W⟫_ℝ=
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
        (compactBoundaryLift D φ) W := by
  let A := w1MatrixBase (globalSmoothTensorGraph D G hG 1)
  let U := compactBoundaryLift D φ
  have hAA : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))),
      ∀ i j : Fin (m+1),A i j x=G x i j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact globalSmoothTensorGraph_base_ae D G hG 1 i j
  have hpt : (fun x => ∑ i : Fin (m+1),∑ j : Fin (m+1),
      A i j x*wkpCoordinateCLM (singleDerivIndex (m+1) j) U x*
        wkpCoordinateCLM (singleDerivIndex (m+1) i) W x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),wkpGradientCLM W x⟫_ℝ := by
    filter_upwards [hAA,wkpGradientCLM_apply_ae U,wkpGradientCLM_apply_ae W,
      compactBoundaryLift_gradient_ae D φ,ae_restrict_mem D.carrier.isOpen.measurableSet]
      with x hAx hUx hWx hφx hx
    have hUrow (j : Fin (m+1)) : wkpCoordinateCLM (singleDerivIndex (m+1) j) U x=(wkpGradientCLM U x) j := (hUx j).symm
    have hWrow (i : Fin (m+1)) : wkpCoordinateCLM (singleDerivIndex (m+1) i) W x=(wkpGradientCLM W x) i := (hWx i).symm
    by_cases hs : x ∈ tsupport φ.toFun
    · calc
        _ = ∑ i : Fin (m+1),∑ j : Fin (m+1),
            fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i*
              (wkpGradientCLM U x) j*(wkpGradientCLM W x) i := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hAx i j,hGmatch x ⟨hx,hφ hs⟩ i j,hUrow j,hWrow i]
        _ = _ := WeightedCalderon.LinearizedLocal.matrix_bilinear _ _ _
    · have hzero : wkpGradientCLM U x=0 := by
        rw [hφx,gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]
      rw [hzero,map_zero,inner_zero_left]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : wkpCoordinateCLM (singleDerivIndex (m+1) j) U x=0 := by
        rw [hUrow j,hzero]
        rfl
      rw [hj0,mul_zero,zero_mul]
  calc
    _ = ∫ x,⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U x),wkpGradientCLM W x⟫_ℝ
        ∂domainMeasure D.carrier :=
      (boundedH1WeightedGradient_pairing D C N hp hC hN γ a hγm hγnonneg hγC ha haBound U W).2
    _ = ∫ x,∑ i : Fin (m+1),∑ j : Fin (m+1),
        A i j x*wkpCoordinateCLM (singleDerivIndex (m+1) j) U x*
          wkpCoordinateCLM (singleDerivIndex (m+1) i) W x
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) :=
      (integral_congr_ae hpt).symm
    _ = _ := (native_matrix_bilinear_integral A
      (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
      (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) W)).2.symm

end WeightedCalderon.SuperquadraticSource
