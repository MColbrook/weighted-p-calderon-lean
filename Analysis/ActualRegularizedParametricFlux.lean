module
public import ActualParametricIntegralQuadraticCoefficients
public import RawNormalizedTensorFamily
/-! Genuine globally smooth parametric models for the transformed p-flux,
using a constructed smooth ordinary flux g. Its actual state-integral
coefficients are jointly smooth, and depend on the SAME primitive values.
The later annular germ argument identifies these models with the literal
original coefficients. Codex AI; attributed adjoint/calculus reuse. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Profile
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} {P : Type}
local notation "E" => EuclideanSpace ℝ (Fin (n+2))

def actualRegularizedParametricFlux (g : E→E)
    (W : P→ℝ) (J : P→E→L[ℝ]E) (Q : P→E) (q : P) (z : E) : E :=
  W q • J q (g (Q q+(J q).adjoint z))

theorem actualRegularizedParametricFlux_contDiff
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : E→E) (hg : ContDiff ℝ ∞ g)
    (W : P→ℝ) (hW : ContDiff ℝ ∞ W)
    (J : P→E→L[ℝ]E) (hJ : ContDiff ℝ ∞ J)
    (Q : P→E) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (Function.uncurry (actualRegularizedParametricFlux g W J Q)) := by
  have hJp : ContDiff ℝ ∞ (fun q : P×E => J q.1) := hJ.comp contDiff_fst
  have hAdj : ContDiff ℝ ∞ (fun q : P×E => (J q.1).adjoint) := by
    convert! (endomorphismAdjointRealCLM n).contDiff.comp hJp using 1
  have hArg : ContDiff ℝ ∞ (fun q : P×E => Q q.1+(J q.1).adjoint q.2) :=
    (hQ.comp contDiff_fst).add (hAdj.clm_apply contDiff_snd)
  exact (hW.comp contDiff_fst).smul (hJp.clm_apply (hg.comp hArg))

theorem actualRegularizedParametricFlux_integral_coefficient_contDiff
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (g : E→E) (hg : ContDiff ℝ ∞ g)
    (W : P→ℝ) (hW : ContDiff ℝ ∞ W)
    (J : P→E→L[ℝ]E) (hJ : ContDiff ℝ ∞ J)
    (Q : P→E) (hQ : ContDiff ℝ ∞ Q) (i j : Fin (n+2)) :
    ContDiff ℝ ∞ (fun q : P×E =>
      WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
        (actualRegularizedParametricFlux g W J Q q.1) 0 q.2 i j) :=
  WeightedCalderon.actual_integral_quadratic_coordinate_coefficient_contDiff
    (actualRegularizedParametricFlux g W J Q)
    (actualRegularizedParametricFlux_contDiff g hg W hW J hJ Q hQ)
    (fun _ => 0) contDiff_const i j

theorem actualRegularizedParametricFlux_integral_coefficient_eq_of_primitive_values
    (g : E→E) (W : P→ℝ) (J : P→E→L[ℝ]E) (Q : P→E)
    (q r : P) (hW : W q=W r) (hJ : J q=J r) (hQ : Q q=Q r)
    (z : E) (i j : Fin (n+2)) :
    WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
        (actualRegularizedParametricFlux g W J Q q) 0 z i j=
      WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient
        (actualRegularizedParametricFlux g W J Q r) 0 z i j := by
  have hFun : actualRegularizedParametricFlux g W J Q q=
      actualRegularizedParametricFlux g W J Q r := by
    funext v
    simp only [actualRegularizedParametricFlux,hW,hJ,hQ]
  exact congrArg (fun f : E→E =>
    WeightedCalderon.actualIntegralQuadraticCoordinateCoefficient f 0 z i j) hFun

end WeightedCalderon.Profile
end
