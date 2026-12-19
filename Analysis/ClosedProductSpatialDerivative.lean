module
public import ClosedProductMixedJetBounds
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The physical spatial derivative is the actual restriction of the full
joint within derivative, including boundary points. Genuine slice derivatives
and unique differentiation on the physical closure prove the identification.
The actual normal-curve derivative is consequently a literal evaluation of
that SAME within jet. Codex AI; Mathlib derivative
chain rule and uniqueness are reused, not a boundary readout certificate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closed_product_fderiv_spatial_restriction
    {Ω : Set E} (hUnique : UniqueDiffOn ℝ (closure Ω))
    (f : P × E → ℝ) (hf : ContDiffOn ℝ ∞ f ((univ : Set P) ×ˢ closure Ω))
    (p : P) (x : E) (hx : x∈closure Ω)
    (hSlice : DifferentiableAt ℝ (fun y => f (p,y)) x) :
    (fderivWithin ℝ f ((univ : Set P) ×ˢ closure Ω) (p,x)).comp
        (ContinuousLinearMap.inr ℝ P E)=fderiv ℝ (fun y => f (p,y)) x := by
  have hDF := (hf.differentiableOn (by simp) (p,x) ⟨mem_univ _,hx⟩).hasFDerivWithinAt
  have hMap : HasFDerivWithinAt (fun y : E => (p,y))
      (ContinuousLinearMap.inr ℝ P E) (closure Ω) x :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x).hasFDerivWithinAt
  have hComp := hDF.comp x hMap (fun y hy => ⟨mem_univ _,hy⟩)
  exact (hUnique x hx).eq hComp hSlice.hasFDerivAt.hasFDerivWithinAt

theorem closed_product_normal_curve_derivative
    {Ω : Set E} (hUnique : UniqueDiffOn ℝ (closure Ω))
    (f : P × E → ℝ) (hf : ContDiffOn ℝ ∞ f ((univ : Set P) ×ˢ closure Ω))
    (p : P) (γ : ℝ → E) (w : E) (hγ : HasDerivAt γ w 0)
    (hx : γ 0∈closure Ω)
    (hSlice : DifferentiableAt ℝ (fun y => f (p,y)) (γ 0)) :
    deriv (fun t : ℝ => f (p,γ t)) 0=
      fderivWithin ℝ f ((univ : Set P) ×ˢ closure Ω) (p,γ 0) (0,w) := by
  have h := hSlice.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hDF := congrArg (fun L : E →L[ℝ] ℝ => L w)
    (closed_product_fderiv_spatial_restriction hUnique f hf p (γ 0) hx hSlice)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] at hDF
  exact h.deriv.trans hDF.symm

end WeightedCalderon.DistributionRegularity
