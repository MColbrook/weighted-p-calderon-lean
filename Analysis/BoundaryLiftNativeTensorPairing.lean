module
public import NativeH1MatrixEnergy

/-! True common-collar DJ/native matrix pairing for a compact ambient
boundary lift against ANY native H1 state, for EVERY real exponent p.
Only the actual common tensor equality on the lift support is used.
Native coefficient/weak-gradient representatives give real integrability
and the exact matrix energy integral; no global DJ upper bound or
admissibility of arbitrary H10 states is inserted.
New proof assembly: Codex AI, extracting the
p-independent part of the accepted weighted bulk-energy argument.
Attributed actual native matrix integral and weak representatives reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open WeightedCalderon.CriticalRegularity
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}

 theorem compactBoundaryLift_native_DJ_pairing
    (D : SmoothBoundedDomain (m+1)) (p : ℝ)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V)
    (W : H¹((D.carrier : Set (Space (m+1))))) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
      (wkpGradientCLM (compactBoundaryLift D φ) x),wkpGradientCLM W x⟫_ℝ)
        (domainMeasure D.carrier) ∧
    nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
      (compactBoundaryLift D φ) W=
      ∫ x,⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (compactBoundaryLift D φ) x),
        wkpGradientCLM W x⟫_ℝ ∂domainMeasure D.carrier := by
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
  have hm := native_matrix_bilinear_integral A
    (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
    (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) W)
  exact ⟨hm.1.congr hpt,hm.2.trans (integral_congr_ae hpt)⟩

end WeightedCalderon.GreenSource
