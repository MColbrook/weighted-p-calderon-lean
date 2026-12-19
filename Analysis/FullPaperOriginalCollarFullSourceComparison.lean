module
public import FullPaperCoupledNativeExteriorSource
public import FullPaperWeightedLiftProjectedCostEquality
/-! The common original bounded boundary cost gives ALL-dual exterior
response covariance for the SAME constructed full-pair sources. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.PhysicalExterior
open WeightedCalderon.GreenSource WeightedCalderon.ExteriorHilbert
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)] {p : ℝ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem coupledNativeExteriorSource_covariance_of_same_boundary_cost
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (B : (frontier (D.carrier : Set (Space (m+1)))→ℝ)→
      (frontier (D.carrier : Set (Space (m+1)))→ℝ)→ℝ)
    (M₁ M₂ : ClosedSubmodule ℝ (Lp (Space (m+1)) 2 (domainMeasure D.carrier)))
    (hM₁ : M₁.toSubmodule=weightedGradientSpace D.carrier p γ₁ a₁)
    (hM₂ : M₂.toSubmodule=weightedGradientSpace D.carrier p γ₂ a₂)
    (K₁ K₂ : BoundaryData (toSourceDomain D) (2 : ℝ)→L[ℝ]
      Lp (Space (m+1)) 2 (domainMeasure D.carrier))
    (hK₁ : IsWeightedBoundaryLift D p γ₁ a₁ B (boundaryLiftOfNative D K₁))
    (hK₂ : IsWeightedBoundaryLift D p γ₂ a₂ B (boundaryLiftOfNative D K₂)) :
    let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩;
    let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩;
    let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)));
    let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)));
    let Q₁ := coupledNativeExteriorSource D γ₁ a₁ O₁ c.source_atlas S₁ M₁ hM₁ K₁
      c.coefficient₁ c.form_coercive₁;
    let Q₂ := coupledNativeExteriorSource D γ₂ a₂ O₂ c.target_atlas S₂ M₂ hM₂ K₂
      c.coefficient₂ c.form_coercive₂;
    ∀ ell : StrongDual ℝ (exteriorJetSpace O₁ c.source_atlas S₁).toSubmodule,
      originalCollarExteriorJetEquiv c
        (Q₂ (ell.comp (originalCollarExteriorJetEquiv c).toContinuousLinearMap)).1=
        (Q₁ ell).1 := by
  letI := c.source_atlas
  letI := c.target_atlas
  letI : CompleteSpace M₁.toSubmodule := M₁.isClosed.completeSpace_coe
  letI : CompleteSpace M₂.toSubmodule := M₂.isClosed.completeSpace_coe
  dsimp only
  intro ell
  let O₁ : Opens (Space (m+1)) := ⟨c.exterior.source,c.exterior.open_source⟩
  let O₂ : Opens (Space (m+1)) := ⟨c.exterior.target,c.exterior.open_target⟩
  let S₁ := frontier (c.enlarged₁.carrier : Set (Space (m+1)))
  let S₂ := frontier (c.enlarged₂.carrier : Set (Space (m+1)))
  let e₁ := nativeExteriorJetEquiv O₁ c.source_atlas S₁
  let e₂ := nativeExteriorJetEquiv O₂ c.target_atlas S₂
  have hQ := projected_boundary_diagonals_eq_of_same_pure_lift_cost
    D γ₁ γ₂ a₁ a₂ B M₁ M₂ hM₁ hM₂ K₁ K₂ hK₁ hK₂
  have hNative := actual_original_collar_all_dual_sources_of_boundary_quadratic_eq
    c M₁ K₁ M₂ K₂ hQ
    (ell.comp e₁.toContinuousLinearEquiv.toContinuousLinearMap)
  have hEll :
      (ell.comp (originalCollarExteriorJetEquiv c).toContinuousLinearMap).comp
          e₂.toContinuousLinearEquiv.toContinuousLinearMap=
        (ell.comp e₁.toContinuousLinearEquiv.toContinuousLinearMap).comp
          c.partial_equiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,originalCollarExteriorJetEquiv,
      ContinuousLinearEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,e₁,e₂,O₁,O₂,S₁,S₂]
  rw [coupledNativeExteriorSource_coordinate,coupledNativeExteriorSource_coordinate]
  rw [hEll]
  have h := congrArg e₁ hNative
  simpa only [originalCollarExteriorJetEquiv,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply,e₁,e₂,O₁,O₂,S₁,S₂] using h
end PalomarPaper
