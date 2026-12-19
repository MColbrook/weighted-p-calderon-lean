module
public import FullPaperGenericMatrixWeakSourceBridge
public import FullPaperSmoothMatrixKernelPropertiesSourceBridge
public import MatrixKernelPointSource
public import MatrixKernelJointIntegrability
import Mathlib.Tactic
/-! The SAME arbitrary smooth-SPD native zero-Dirichlet inverse kernel has the
full pure Dirichlet contract, including all raw H01 test uniqueness. AE
ellipticity and the actual smooth coefficient recover the pointwise lower bound;
no pointwise bound, inverse, kernel or regularity certificate is supplied.
Attributed actual native source/kernel constructions, PDEAtlas weak graphs,
Mathlib open-volume continuity uniqueness and full LF column calculus reused.
Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.PhysicalExterior
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nativeSmoothMatrix_pointwise_ellipticity {m : ℕ}
    (D : WeightedCalderon.WeakProblem.SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α) :
    ∀ x∈(D.carrier : Set (Space (m+1))),MatrixEllipticLowerBound (C x) α := by
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  have hrows : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),∀ i j : Fin (m+1),A i j x=C x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      globalSmoothTensorGraph_base_ae D C hC 1 i j
  intro x hx ξ
  let f (y : Space (m+1)) : ℝ :=
    (∑ i,∑ j,C y i j*ξ j*ξ i)-α*(∑ i,ξ i*ξ i)
  have hf : ContinuousOn f (D.carrier : Set (Space (m+1))) := by
    have hg : ContDiffOn ℝ ∞ f univ :=
      (ContDiffOn.sum (fun i _ => ContDiffOn.sum
        (fun j _ => ((hC.1 i j).mul contDiffOn_const).mul contDiffOn_const))).sub
          contDiffOn_const
    exact hg.continuousOn.mono (subset_univ _)
  have hAE : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))),0≤f y := by
    filter_upwards [hrows,hA.2] with y hy hb
    have hh := hb ξ
    change α*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j y*ξ j*ξ i at hh
    simp_rw [hy] at hh
    exact sub_nonneg.mpr hh
  have hh := continuous_nonnegative_of_ae (D.carrier : Set (Space (m+1)))
    D.carrier.isOpen f hf hAE x hx
  change α*(∑ i,ξ i*ξ i)≤principalEnergy (C x) ξ
  have he : principalEnergy (C x) ξ=∑ i,∑ j,C x i j*ξ j*ξ i := by
    unfold principalEnergy
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact sub_nonneg.mp hh

theorem actualMatrixSourceKernel_isDirichletMatrixKernel {m : ℕ}
    (D : WeightedCalderon.WeakProblem.SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α) :
    IsDirichletMatrixKernel D.carrier C
      (actualMatrixSourceKernel D C hC hA
        (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)) := by
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  let G := actualMatrixSourceKernel D C hC hA
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
  let S := matrixDirichletSource (Nat.succ_pos m) D.bounded A hA
  have hPoint := nativeSmoothMatrix_pointwise_ellipticity D C hC hA
  have hProps := actualMatrixSourceKernel_properties D C hC hA
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
  have hSym : ∀ x y,G (x,y)=G (y,x) := hProps.2.2.1
  have hJoint : LocallyIntegrableOn G
      ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1)))) volume :=
    matrixKernel_joint_locallyIntegrable D C hC hA hPoint
  have hArep : ∀ i j,(A i j : Space (m+1)→ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => C x i j := fun i j => globalSmoothTensorGraph_base_ae D C hC 1 i j
  refine ⟨?_,?_⟩
  · apply matrixKernelProperties_of_smooth_columns D.carrier C
      (fun i j => (hC.1 i j).mono (subset_univ _)) G hProps.1 hJoint
      (fun x _ y _ => hSym x y)
    · intro y hy
      rw [locallyIntegrableOn_iff D.carrier.isOpen.isLocallyClosed]
      intro K hKD hK
      exact (matrixKernel_integrable_on_compact D C hC hA hPoint y hy K hK hKD).congr
        (.of_forall (fun x => hSym y x))
    · intro y hy φ
      have hh := matrixKernel_distribution_point_source D C hC hA hPoint y hy φ
      have he : (fun x => G (y,x)*(-matrixOperator C φ x)) =
          (fun x => G (x,y)*(-matrixOperator C φ x)) :=
        funext (fun x => by rw [hSym y x])
      change Integrable (fun x => G (y,x)*(-matrixOperator C φ x))
        (domainMeasure D.carrier) ∧
        (∫ x,G (y,x)*(-matrixOperator C φ x) ∂domainMeasure D.carrier)=φ y at hh
      rw [he] at hh
      exact hh
  · intro φ
    let F := compactTestSource D.carrier D.bounded φ
    have hF : (F : Space (m+1)→ℝ) =ᵐ[domainMeasure D.carrier] φ.toFun :=
      compactTestSource_ae D.carrier D.bounded φ
    let U : H01 D.carrier := ofNativeH01 (S F)
    have hWeak : IsMatrixWeakSolution D.carrier C φ.toFun
        (h01Base U) (h01Gradient U) := by
      apply (isMatrixWeakSolution_iff_native_matrix D.carrier C A hArep φ F hF U).mpr
      intro W
      rw [toNative_ofNative_H01]
      exact matrixDirichletSource_weak (Nat.succ_pos m) D.bounded A hA F W
    refine ⟨U,hWeak,?_,?_⟩
    · intro V hV
      have hVN := (isMatrixWeakSolution_iff_native_matrix
        D.carrier C A hArep φ F hF V).mp hV
      have he : toNativeH01 V=S F :=
        matrixDirichletSource_unique (Nat.succ_pos m) D.bounded A hA F
          (toNativeH01 V) hVN
      simpa only [ofNative_toNative_H01] using!
        congrArg (fun W => ofNativeH01 W) he
    · have hReading := matrixSmoothSourceReading_ae D C hC hA hPoint φ
      filter_upwards [hReading,ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hxD
      have hPointRead := matrixKernel_represents_every_compact_smooth_source
        D C hC hA hPoint x hxD φ
      refine ⟨hPointRead.1,?_⟩
      rw [h01Base_eq_native,toNative_ofNative_H01]
      exact hx.symm.trans hPointRead.2.symm

end PalomarPaper
end
