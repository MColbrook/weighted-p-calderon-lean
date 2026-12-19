module
public import FullPaperMatrixColumnRestriction
public import FullPaperKernelSmoothDifferenceDistribution
public import FullPaperUniformDirichletKernelExactSourceBridge
public import ContinuousSuperquadraticGreenComparison
/-! Exact canonical superquadratic matrix kernel and its true Dirichlet
comparison on EVERY regular relatively compact open room, in dimension two
as well. The named native kernel is retained throughout. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.SuperquadraticSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

def boundaryJoinedRegularOpen (D : SmoothBoundedDomain (m+1))
    (a : Space (m+1) → Space (m+1))
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Gamma : Set (Space (m+1))) : TopologicalSpace.Opens (Space (m+1)) :=
  ⟨boundaryJoinedRegular (D.carrier : Set (Space (m+1))) a Gamma,
    Accessibility.boundaryJoinedRegular_isOpen (toSourceDomain D) a ha Gamma⟩

theorem canonical_superquadratic_matrix_kernel_properties
    (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Gamma : Set (Space (m+1)))
    (hGamma : Gamma ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hNon : ∀ P∈Gamma,a P≠0)
    (haR : ContDiffOn ℝ ∞ a
      (boundaryJoinedRegular (D.carrier : Set (Space (m+1))) a Gamma)) :
    let R := boundaryJoinedRegularOpen D a ha Gamma
    let G := continuousSuperquadraticGreenKernel (toSourceDomain D)
      hp gamma a hgamma ha Gamma hGamma hNon haR
    MatrixKernelProperties R (linearizedConductivity p gamma a) G
      (kernelDistribution R G) := by
  intro R G
  have hRO : (R : Set (Space (m+1))) ⊆ D.carrier :=
    (Accessibility.boundaryJoinedRegular_subset_regular D.carrier a Gamma).trans
      inter_subset_left
  have hGammaSmooth := original_weight_smooth_on_boundaryJoined
    (toSourceDomain D) gamma a hgamma Gamma
  have hne : ∀ x∈(R : Set (Space (m+1))),a x≠0 :=
    fun x hx => (Accessibility.boundaryJoinedRegular_subset_regular
      D.carrier a Gamma hx).2
  apply matrixKernelProperties_of_linearized_columns R p gamma a
    hGammaSmooth haR hne G
  · exact continuousSuperquadraticGreenKernel_smooth
      (toSourceDomain D) hp gamma a hgamma ha Gamma hGamma hNon haR
  · exact continuousSuperquadraticGreenKernel_locallyIntegrable_joint
      (toSourceDomain D) hp gamma a hgamma ha Gamma hGamma hNon haR
  · exact continuousSuperquadraticGreenKernel_symmetric
      (toSourceDomain D) hp gamma a hgamma ha Gamma hGamma hNon haR
  · exact continuousSuperquadraticGreenKernel_locallyIntegrable_columns
      (toSourceDomain D) hp gamma a hgamma ha Gamma hGamma hNon haR
  · intro y hy phi
    exact linearized_column_equation_restrict D.carrier R hRO p gamma a
      hGammaSmooth haR hne G y
      (continuousSuperquadraticGreenKernel_point_source_columns
        (toSourceDomain D) hp gamma a hgamma ha Gamma hGamma hNon haR y hy) phi

theorem canonical_superquadratic_dirichlet_comparison
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2 < p)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (Gamma : Set (Space (m+1)))
    (hGamma : Gamma ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hNon : ∀ P∈Gamma,a P≠0)
    (haR : ContDiffOn ℝ ∞ a
      (boundaryJoinedRegular (D.carrier : Set (Space (m+1))) a Gamma)) :
    let R := boundaryJoinedRegularOpen D a ha Gamma
    let G := continuousSuperquadraticGreenKernel (toSourceDomain D)
      hp gamma a hgamma ha Gamma hGamma hNon haR
    HasSmallRoomDirichletComparison R (linearizedConductivity p gamma a) G := by
  intro R G W hW
  let Ds := toSourceDomain D
  let b := actualContinuousSourceBounds Ds p gamma a hgamma ha
  have hRO : (R : Set (Space (m+1))) ⊆ D.carrier :=
    (Accessibility.boundaryJoinedRegular_subset_regular D.carrier a Gamma).trans
      inter_subset_left
  have hWR : (W : Set (Space (m+1))) ⊆ R := subset_closure.trans hW
  have hWO : (W : Set (Space (m+1))) ⊆ D.carrier := hWR.trans hRO
  have hGammaSmooth := original_weight_smooth_on_boundaryJoined Ds gamma a hgamma Gamma
  obtain ⟨delta,hdelta,hLower,H,hH,hOff⟩ :=
    continuousSuperquadraticGreenKernel_comparison_on_every_regular_window
      Ds hp gamma a hgamma ha Gamma hGamma hNon haR W hW
  let GB := continuousLocalDirichletGreenKernel
    Ds hp gamma a hgamma ha Gamma haR W hW delta hdelta hLower
  have hGB : IsDirichletMatrixKernel W (linearizedConductivity p gamma a) GB := by
    exact uniformGreenKernel_isDirichletMatrixKernel W hn
      (D.bounded.subset hWO) p b.lower b.upper delta b.radius
      (lt_trans (by norm_num : (1 : ℝ)<2) hp) b.lower_pos b.upper_nonneg hdelta
      b.radius_pos gamma a (hGammaSmooth.mono hWR) (haR.mono hWR)
      (fun x hx => b.weight_lower_point x (hWO hx))
      (fun x hx => b.weight_upper_point x (hWO hx)) hLower
      (fun x hx => b.field_upper_point x (hWO hx))
  refine ⟨GB,H,hGB,hH,hOff,?_⟩
  apply kernelDistribution_add_of_off_diagonal W G GB H
  · exact (canonical_superquadratic_matrix_kernel_properties
      D hp gamma a hgamma ha Gamma hGamma hNon haR).2.1.mono_set
        (fun z hz => ⟨hWR hz.1,hWR hz.2⟩)
  · exact hGB.1.2.1
  · exact hH
  · exact hOff

end PalomarPaper
end
