module
public import ActualRegularizedParametricFlux
public import ActualIntegralQuadraticCoefficientGerms
public import TransformedFlux
/-! The smooth annular model agrees as a germ with the literal translated
transformed flux. Its integral coefficients are exactly the paper's
coefficients, including their fixed base point; no alternate factorization
or arbitrary coefficient selection is substituted. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

theorem actualRegularizedParametricFlux_eventuallyEq_translated_flux
    {n : ℕ} {P : Type}
    (g : EuclideanSpace ℝ (Fin (n+2)) → EuclideanSpace ℝ (Fin (n+2)))
    (W : P→ℝ)
    (J : P→EuclideanSpace ℝ (Fin (n+2)) →L[ℝ] EuclideanSpace ℝ (Fin (n+2)))
    (Q : P→EuclideanSpace ℝ (Fin (n+2))) (q : P)
    (p gamma jac : ℝ)
    (L : EuclideanSpace ℝ (Fin (n+2)) →L[ℝ] EuclideanSpace ℝ (Fin (n+2)))
    (Z z : EuclideanSpace ℝ (Fin (n+2)))
    (hW : W q=gamma/jac) (hJ : J q=L) (hQ : Q q=L.adjoint Z)
    (hg : g =ᶠ[𝓝 (L.adjoint (Z+z))] flux p 1) :
    actualRegularizedParametricFlux g W J Q q =ᶠ[𝓝 z]
      (fun v => transformedFlux p gamma jac L (Z+v)) := by
  have hPath : Continuous (fun v => L.adjoint (Z+v)) :=
    L.adjoint.continuous.comp (continuous_const.add continuous_id)
  have hComp := hg.comp_tendsto hPath.continuousAt.tendsto
  filter_upwards [hComp] with v hv
  change W q • J q (g (Q q+(J q).adjoint v))=
    (gamma/jac) • L (flux p 1 (L.adjoint (Z+v)))
  simp only [Function.comp_apply] at hv
  rw [hW,hJ,hQ,←map_add,hv]

theorem actualRegularizedParametricFlux_integral_coefficient_eq_literal
    {n : ℕ} {P : Type}
    (g : EuclideanSpace ℝ (Fin (n+2)) → EuclideanSpace ℝ (Fin (n+2)))
    (W : P→ℝ)
    (J : P→EuclideanSpace ℝ (Fin (n+2)) →L[ℝ] EuclideanSpace ℝ (Fin (n+2)))
    (Q : P→EuclideanSpace ℝ (Fin (n+2))) (q : P)
    (p gamma jac : ℝ)
    (L : EuclideanSpace ℝ (Fin (n+2)) →L[ℝ] EuclideanSpace ℝ (Fin (n+2)))
    (Z z : EuclideanSpace ℝ (Fin (n+2))) (i j : Fin (n+2))
    (hW : W q=gamma/jac) (hJ : J q=L) (hQ : Q q=L.adjoint Z)
    (hg : ∀ t∈Icc (0:ℝ) 1,
      g =ᶠ[𝓝 (L.adjoint (Z+t • z))] flux p 1) :
    WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
      (actualRegularizedParametricFlux g W J Q q) 0 z i j =
    WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
      (transformedFlux p gamma jac L) Z z i j := by
  calc
    _ = WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
        (fun v => transformedFlux p gamma jac L (Z+v)) 0 z i j := by
      apply WeightedCalderon.actual_integral_quadratic_coordinate_coefficient_eq_of_segment_germs
      intro t ht
      simpa only [zero_add] using
        actualRegularizedParametricFlux_eventuallyEq_translated_flux
          g W J Q q p gamma jac L Z (t • z) hW hJ hQ (hg t ht)
    _ = _ := WeightedCalderon.actual_integral_quadratic_coordinate_coefficient_translation
      (transformedFlux p gamma jac L) Z z i j

end WeightedCalderon.Profile
end
