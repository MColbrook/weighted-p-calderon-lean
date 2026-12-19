module
public import PairedPhysicalKernelPointTransport
public import ActualKernelRectangleGreenIdentification
public import MatchedPhysicalSourceKernelRectangle
public import ActualMatchedKernelWindow
/-! Pointwise physical covariance of the SAME selected measured Green kernels.
Actual matched residual laws construct the genuine-Q rectangles; their exact
LF tensor actions identify them with the selected whole-frontier distributions.
No caller rectangle, kernel equality or source replacement is used.
Codex AI; actual measured source/residual kernels,
physical H1 covariance and native LF tensor density reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_paired_selected_green_kernels_agree
    (D0 D₁ D₂ : SmoothBoundedDomain (m+1))
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hSourceD : E.source⊆D₁.carrier) (hTargetD : E.target⊆D₂.carrier)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (metricVolumeMeasure E.source g₁))
    (hT : ∀ f,(T f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
      (fun x => f (E x)))
    (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
    (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target)
    (hN₁ : ∀ f,(N₁ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.source]
      (fun x => chartVolume g₁ x*f x))
    (hN₂ : ∀ f,(N₂ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.target]
      (fun x => chartVolume g₂ x*f x))
    (Q₁ : DerivLp (m+1) 2 (D₁.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₁.carrier : Set (X (m+1))))
    (Q₂ : DerivLp (m+1) 2 (D₂.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₂.carrier : Set (X (m+1))))
    (hState : ∀ F : Lp ℝ 2 (metricVolumeMeasure E.target g₂),
      restrictCLM E.open_source.measurableSet hSourceD
        (Q₁ (sourceExtension (D₁.carrier : Set (X (m+1))) E.source
          E.open_source.measurableSet (N₁ (T F)))).val=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
        (restrictCLM E.open_target.measurableSet hTargetD
          (Q₂ (sourceExtension (D₂.carrier : Set (X (m+1))) E.target
            E.open_target.measurableSet (N₂ F))).val))
    (C1 C2 : MetricField (m+1)) (hC1 : SmoothMetric univ C1)
    (hC2 : SmoothMetric univ C2) {α1 α2 : ℝ}
    (hA1 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D₁ C1 hC1 1)) α1)
    (hA2 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D₂ C2 hC2 1)) α2)
    (V1 V2 : Set (X (m+1)))
    (w1 : ActualMatchedKernelWindow D0 D₁ C1 hC1 hA1 Q₁ V1)
    (w2 : ActualMatchedKernelWindow D0 D₂ C2 hC2 hA2 Q₂ V2)
    (hSym1 : ∀ F H,
      ⟪baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D₁.bounded
        (w1MatrixBase (globalSmoothTensorGraph D₁ C1 hC1 1)) hA1 Q₁ F),H⟫_ℝ=
      ⟪F,baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D₁.bounded
        (w1MatrixBase (globalSmoothTensorGraph D₁ C1 hC1 1)) hA1 Q₁ H)⟫_ℝ)
    (hLocal1 : ∀ F,∀ σ : 𝓓((⊤ : Opens (X (m+1))),ℝ),
      tsupport σ.toFun⊆V1 →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₁.carrier : Set (X (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator
          (w1MatrixBase (globalSmoothTensorGraph D₁ C1 hC1 1)))
          (matchedPhysicalSourceResidual (Nat.succ_pos m) D₁.bounded
            (w1MatrixBase (globalSmoothTensorGraph D₁ C1 hC1 1)) hA1 Q₁ F)
          (cutoffH10 D₁.carrier.isOpen σ v)=0)
    (hSym2 : ∀ F H,
      ⟪baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D₂.bounded
        (w1MatrixBase (globalSmoothTensorGraph D₂ C2 hC2 1)) hA2 Q₂ F),H⟫_ℝ=
      ⟪F,baseCoordCLM (matchedPhysicalSourceResidual (Nat.succ_pos m) D₂.bounded
        (w1MatrixBase (globalSmoothTensorGraph D₂ C2 hC2 1)) hA2 Q₂ H)⟫_ℝ)
    (hLocal2 : ∀ F,∀ σ : 𝓓((⊤ : Opens (X (m+1))),ℝ),
      tsupport σ.toFun⊆V2 →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₂.carrier : Set (X (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator
          (w1MatrixBase (globalSmoothTensorGraph D₂ C2 hC2 1)))
          (matchedPhysicalSourceResidual (Nat.succ_pos m) D₂.bounded
            (w1MatrixBase (globalSmoothTensorGraph D₂ C2 hC2 1)) hA2 Q₂ F)
          (cutoffH10 D₂.carrier.isOpen σ v)=0)
    :
    ∀ x y,x∈(w1.room : Set (X (m+1)))∩E.source →
      y∈(w1.room : Set (X (m+1)))∩E.source →
      E x∈(w2.room : Set (X (m+1))) →
      E y∈(w2.room : Set (X (m+1))) → x≠y →
      actualMatchedKernelFunction D₁ C1 hC1 hA1 w1.residual (x,y)=
        actualMatchedKernelFunction D₂ C2 hC2 hA2 w2.residual (E x,E y) := by
  intro x y hx hy hx₂ hy₂ hne
  obtain ⟨r1,hxV,hyU⟩ := exists_actual_matched_source_kernel_rectangle_at
    D₁ C1 hC1 hA1 Q₁ (w1.room : Set (X (m+1))) w1.room.isOpen w1.inside
    hSym1 (fun F σ hs v => hLocal1 F σ (hs.trans w1.room_inside) v) x y hx.1 hy.1 hne
  have hneE : E x≠E y := fun he => hne (E.injOn hx.2 hy.2 he)
  obtain ⟨r2,hxV₂,hyU₂⟩ := exists_actual_matched_source_kernel_rectangle_at
    D₂ C2 hC2 hA2 Q₂ (w2.room : Set (X (m+1))) w2.room.isOpen w2.inside
    hSym2 (fun F σ hs v => hLocal2 F σ (hs.trans w2.room_inside) v)
    (E x) (E y) hx₂ hy₂ hneE
  have hId1 := actual_source_kernel_rectangle_eq_selected_green
    D₁ Q₁ (w1.room : Set (X (m+1))) r1 w1.room w1.inside
    (subset_closure.trans r1.closureV) (subset_closure.trans r1.closureU)
    (matchedSourceKernelDistribution D₁ C1 hC1 hA1 w1.residual w1.room)
    (actualMatchedKernelFunction D₁ C1 hC1 hA1 w1.residual)
    w1.regular (fun Ψ => (w1.function_action Ψ).2) w1.tensor_source
  have hId2 := actual_source_kernel_rectangle_eq_selected_green
    D₂ Q₂ (w2.room : Set (X (m+1))) r2 w2.room w2.inside
    (subset_closure.trans r2.closureV) (subset_closure.trans r2.closureU)
    (matchedSourceKernelDistribution D₂ C2 hC2 hA2 w2.residual w2.room)
    (actualMatchedKernelFunction D₂ C2 hC2 hA2 w2.residual)
    w2.regular (fun Ψ => (w2.function_action Ψ).2) w2.tensor_source
  calc
    _ = r1.kernel (x,y) := (hId1 ⟨hxV,hyU⟩).symm
    _ = r2.kernel (E x,E y) := actual_paired_source_kernel_rectangles_agree_at
      D₁ D₂ E hE hEi hTarget hSourceD hTargetD g₁ g₂ hg₁ hg₂ hMetric
      T hT N₁ N₂ hN₁ hN₂ Q₁ Q₂ hState
      (w1.room : Set (X (m+1))) (w2.room : Set (X (m+1))) r1 r2
      x y ⟨hxV,hx.2⟩ ⟨hyU,hy.2⟩ hxV₂ hyU₂
    _ = _ := hId2 ⟨hxV₂,hyU₂⟩

end WeightedCalderon.PhysicalExterior
