module
public import ExteriorCappedEnergy
public import CappedWeakPrincipalEnergy

/-! True vector weak gradient of each actual exterior nonlinear H10 test.
The real weak H2 Hessian symmetry and the ACTUAL symmetric derivative of
the constructed test map identify its transposed component derivative with
HessianW(DJext(DW)e_k). No classical Hessian or regularity/energy premise is
supplied. The derivative identity input is constructed by the source-only
exterior test theorem; this helper does not assume a desired PDE estimate.
Reuse Analytic AI actual weakHessian/radial-gradient identity and Mathlib
finite Euclidean coordinates, retaining original PDEAtlas attribution.
New assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 theorem exterior_test_gradient_eq_weakHessian_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WkpSpaceOn n 2 2 Ω)
    (A r τ : ℝ) (hτ : 0 < τ) (T : Fin n → H10SpaceOn n Ω)
    (hDT : ∀ᵐ x ∂domainMeasure n Ω,∀ k j,
      wkpCoordinateCLM (singleDerivIndex n j) (T k).val x=
        fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
          (wkpGradientCLM (partialDerivCLM j W) x) k) :
    ∀ᵐ x ∂domainMeasure n Ω,∀ k,
      wkpGradientCLM (T k).val x=weakHessianMap W x
        (fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) (EuclideanSpace.single k 1)) := by
  have hgrad := ae_all_iff.2 (fun k : Fin n => wkpGradientCLM_apply_ae (T k).val)
  filter_upwards [hDT,hgrad,weakRadialTestGradient_eq_ae W] with x hd hg hx k
  let S := fderiv ℝ (nativeExteriorFlux A (cappedRegularizedFlux (r+2) 1 1 τ :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
  have hs (v w : EuclideanSpace ℝ (Fin n)) : ⟪S v,w⟫_ℝ=⟪v,S w⟫_ℝ :=
    nativeExteriorCappedFlux_fderiv_symmetric A r τ hτ _ v w
  calc
    wkpGradientCLM (T k).val x=weakRadialTestGradient W S x k := by
      apply PiLp.ext
      intro j
      change wkpGradientCLM (T k).val x j=(S (wkpGradientCLM (partialDerivCLM j W) x)) k
      rw [hg k j]
      exact hd k j
    _ = _ := hx S hs k

end WeightedCalderon.Extension
