module
public import FullPaperMatrixH1EnergySourceBridge
public import FullPaperBoundaryH12NativeFormPullback
public import GlobalTensorSobolevData
/-! The usual full rough matrix DN form is constructed from any global
smooth SPD coefficient. Genuine physical trace, harmonic uniqueness and
the literal energy against every same-trace H1 extension are proved.
Codex AI; actual matrix Dirichlet construction and trace density reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open scoped ENNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local instance {m : ℕ} : Fact (0 < m+1) := ⟨by omega⟩

theorem matrixPhysicalBoundaryForm_is_matrix_boundary_form {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : MatrixField (m+1))
    (hA : SmoothPositiveMatrix univ A) {alpha : ℝ}
    (hUE : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) alpha) :
    IsMatrixBoundaryForm D A
      (boundaryH12FormOfNative D (matrixPhysicalBoundaryForm (toSourceDomain D)
        (w1MatrixBase (globalSmoothTensorGraph (toSourceDomain D) A hA 1)) hUE)) := by
  let Ds := toSourceDomain D
  let B : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞
      (D.carrier : Set (Space (m+1))) := w1MatrixBase (globalSmoothTensorGraph Ds A hA 1)
  let Q := matrixPhysicalBoundaryForm Ds B hUE
  have hMatch : ∀ i j,(B i j : Space (m+1)→ℝ)
      =ᵐ[domainMeasure D.carrier] fun x => A x i j := by
    intro i j
    simpa only [B,w1MatrixBase,wkpBaseCoordinateCLM_apply,WeakProblem.domainMeasure,
      SobolevSpace.domainMeasure,PalomarPaper.domainMeasure,WeakProblem.Space,toSourceDomain,Ds] using
      globalSmoothTensorGraph_base_ae Ds A hA 1 i j
  have hSym : ∀ F G,Q F G=Q G F :=
    matrixPhysicalBoundaryForm_symmetric Ds B hUE
      (smoothTensor_native_matrix_symmetric Ds A hA)
  have hBound : ∃ C : ℝ,0≤C ∧ ∀ F G,|Q F G|≤C*‖F‖*‖G‖ := by
    obtain ⟨C,hC,hBound⟩ := Q.isBoundedBilinearMap.bound
    exact ⟨C,hC.le,fun F G => by simpa only [Real.norm_eq_abs] using hBound F G⟩
  refine ⟨fun atlas => boundaryH12FormOfNative_bounded_symmetric D atlas Q hSym hBound,
    actualH1SurfaceTrace D,actualH1SurfaceTrace_is_trace D,?_⟩
  intro f hf
  let F := boundaryH12NativeDatum D f
  let US : H¹((D.carrier : Set (Space (m+1)))) := matrixPhysicalDirichletMap Ds B hUE F
  let U := ofNativeHk US
  have hUweak : IsMatrixWeakSolution D.carrier A (fun _ => 0)
      (hkBase U) (h1Gradient U) := by
    apply (isMatrixWeakSolution_zero_iff_native D.carrier A B hMatch U).mpr
    intro W
    simpa only [U,toNative_ofNative_Hk,US,Ds,toSourceDomain] using!
      matrixPhysicalDirichletMap_weak Ds B hUE F W
  refine ⟨U,?_,hUweak,?_,?_⟩
  · apply (actualH1SurfaceTrace_boundary_datum D f hf U).mpr
    simpa only [U,toNative_ofNative_Hk,US] using
      matrixPhysicalDirichletMap_trace Ds B hUE F
  · intro V hVT hVW
    have ht := (actualH1SurfaceTrace_boundary_datum D f hf V).mp hVT
    have hw := (isMatrixWeakSolution_zero_iff_native D.carrier A B hMatch V).mp hVW
    have heq := matrixPhysicalDirichletMap_eq_of_weak_trace Ds B hUE F
      (toNativeHk V) ht hw
    calc
      V = ofNativeHk (toNativeHk V) := (ofNative_toNative_Hk V).symm
      _ = ofNativeHk US := congrArg ofNativeHk heq.symm
      _ = U := rfl
  · intro g hg V hVT
    let G := boundaryH12NativeDatum D g
    let UG : H¹((D.carrier : Set (Space (m+1)))) := matrixPhysicalDirichletMap Ds B hUE G
    have ht := (actualH1SurfaceTrace_boundary_datum D g hg V).mp hVT
    have hd := (physicalTraceTwo_eq_iff_sub_mem_H10 Ds (toNativeHk V) UG).mp
      (ht.trans (matrixPhysicalDirichletMap_trace Ds B hUE G).symm)
    let W : H¹₀((D.carrier : Set (Space (m+1)))) := ⟨toNativeHk V-UG,hd⟩
    have hz := matrixPhysicalDirichletMap_weak Ds B hUE F W
    rw [←nativeH1MatrixEnergy_H10_right] at hz
    change nativeH1MatrixEnergy B US (toNativeHk V-UG)=0 at hz
    rw [nativeH1MatrixEnergy_sub_right] at hz
    have hEnergy := nativeH1MatrixEnergy_eq_pure D.carrier A B hMatch U V
    refine ⟨hEnergy.1,?_⟩
    change Q F G=_
    rw [matrixPhysicalBoundaryForm_apply]
    calc
      nativeH1MatrixEnergy B US UG =
          nativeH1MatrixEnergy B US (toNativeHk V) := (sub_eq_zero.mp hz).symm
      _ = _ := by simpa only [U,toNative_ofNative_Hk] using hEnergy.2

theorem exists_usual_matrix_boundary_form {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (A : MatrixField (m+1))
    (hA : SmoothPositiveMatrix univ A) :
    ∃ B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ,
      IsMatrixBoundaryForm D A B := by
  obtain ⟨alpha,hUE⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic
    (toSourceDomain D) A hA 1
  exact ⟨_,matrixPhysicalBoundaryForm_is_matrix_boundary_form D A hA hUE⟩

end PalomarPaper
end
