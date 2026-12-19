module
public import ActualMatchedCompactGreen
public import ActualMatchedKernelWindow

/-! Reuse the actual SAME-Q window schema near ANY compact set containing
the original frontier. Different genuine comparison metrics/inverses give
identical actual kernels on common rooms because the original Q is IDENTICAL.
No kernel equality, source covariance or analytic certificate is supplied.
Codex AI; attributed physical tensor uniqueness reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem exists_actual_matched_kernel_window_of_compact_green
    (D0 D : SmoothBoundedDomain (m+1)) (K : Set X)
    (hΓK : frontier (D0.carrier : Set X)⊆K)
    (C : MetricField (m+1)) (hC : SmoothMetric univ C) {α : ℝ}
    (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set X) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X))
    (V : Set X) (hM : ActualMatchedCompactGreenConclusions D K C hC hA Q V) :
    ∃ w : ActualMatchedKernelWindow D0 D C hC hA Q V,K⊆w.room := by
  obtain ⟨ψ,N,hND,hKN,hNV,hψN,Kern,hKs,hKsym,hRep,hSmooth,hFun,hSym,
    hFirst,hSecond,hRead⟩ := hM
  exact ⟨⟨N,hND,hΓK.trans hKN,hNV,Kern,hKs,hKsym,hSmooth,hFun,hSym,
    hFirst,hRead⟩,hKN⟩

theorem ActualMatchedKernelWindow.agree_same_source
    (D0 D : SmoothBoundedDomain (m+1))
    (C1 C2 : MetricField (m+1)) (hC1 : SmoothMetric univ C1)
    (hC2 : SmoothMetric univ C2) {α1 α2 : ℝ}
    (hA1 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C1 hC1 1)) α1)
    (hA2 : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D C2 hC2 1)) α2)
    (Q : DerivLp (m+1) 2 (D.carrier : Set X) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X))
    (V1 V2 : Set X)
    (w1 : ActualMatchedKernelWindow D0 D C1 hC1 hA1 Q V1)
    (w2 : ActualMatchedKernelWindow D0 D C2 hC2 hA2 Q V2) :
    EqOn (actualMatchedKernelFunction D C1 hC1 hA1 w1.residual)
      (actualMatchedKernelFunction D C2 hC2 hA2 w2.residual)
      (OffDiagonal ((w1.room : Set X)∩(w2.room : Set X))) := by
  exact ActualMatchedKernelWindow.agree_exterior
    D0 D C1 C2 hC1 hC2 hA1 hA2 Q Q V1 V2 w1 w2 D.carrier
      (w1.room⊓w2.room) le_rfl inf_le_left inf_le_right
        (inf_le_left.trans w1.inside) (by intro F;rfl)

end WeightedCalderon.PhysicalExterior
