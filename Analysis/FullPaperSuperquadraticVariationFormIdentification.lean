module
public import production_contract_full.SecondVariationStatements
public import FullPaperBoundaryH12FormIdentification
public import FullPaperSuperquadraticPhysicalMinimum
public import ActualSuperquadraticExteriorSource
/-! The SAME given full variational form is the genuine native weighted
boundary form on EVERY rough trace. Actual affine minima identify compact
diagonals; actual H1/2 density and polarization derive the full form identity. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory WeightedCalderon SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource
open scoped ContDiff ENNReal Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem superquadratic_variation_form_eq_native
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (f0 : Space (m+1)→ℝ)
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (hVariation : HasFullWeightedBoundaryVariation D p gamma f0 a B) :
    ∀ f g,MemBoundaryH12 D f → MemBoundaryH12 D g →
      B f g=boundaryH12FormOfNative D
        (actualSuperquadraticDataForm (toSourceDomain D) hp gamma a hgamma ha) f g := by
  let Ds := toSourceDomain D
  let Q := actualSuperquadraticDataForm Ds hp gamma a hgamma ha
  let b := actualContinuousSourceBounds Ds p gamma a hgamma ha
  have hSym : ∀ F G,Q F G=Q G F := by
    intro F G
    dsimp only [Q]
    rw [PhysicalExterior.actualSuperquadraticDataForm_eq_projected]
    exact HilbertBoundary.boundaryForm_symmetric _ _ _
  apply boundaryH12Form_eq_native_of_compact_diagonal D
    (sourceSmoothBoundaryAtlas D) B (hVariation.1 _) Q hSym
  intro phi
  obtain ⟨r,_hr,_hNorm,hCost,_hRest⟩ := (hVariation.2.2 phi).2
  let U := compactBoundaryLift Ds phi
  let Phi := physicalFractionalTraceTwo Ds U
  have hTrace : physicalTraceTwo Ds U=physicalBoundaryValueTwo Ds Phi :=
    (physicalBoundaryValueTwo_fractionalTraceTwo Ds U).symm
  have hRead : (wkpGradientCLM U : Space (m+1)→Space (m+1))
      =ᵐ[domainMeasure D.carrier] gradient phi.toFun := by
    simpa only [U] using! compactBoundaryLift_gradient_ae Ds phi
  obtain ⟨_r,_hMin,_hSelf,hActual,_hInd,_hConormal⟩ :=
    actual_superquadratic_physical_minimum_and_conormal
      D hp b.upper b.radius b.upper_nonneg b.radius_pos.le
      gamma a b.weight_measurable b.weight_nonneg b.weight_upper
      b.field_memLp b.field_upper_ae Phi U hTrace _ hRead
  exact hCost.trans hActual.symm

end PalomarPaper
end
